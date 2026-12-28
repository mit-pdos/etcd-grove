/-
**The raft network** (D21 stage M2, 2026-10-19; D21b (A), `notes/decisions.md`, "D21 M2: the
network contract designed"). Lean-first (no Rocq counterpart). `rafthttp` is names-only: these
are the terms of its trust-boundary contract (`Transport.Start`, `AddPeer`, `AddRemote` and the
started transport's `Send`), not a proof of rafthttp.

A cluster's network has names `γn` (`NetNames`): what a message carries (`NetPayload`: a
persistent part `P`, read by every delivery of the message, and a one-shot part `O`, with
`once` the messages delivered at most once and `dup` the one-shot part of any other message
anew), the members' slots (`netSlot γn id`, exclusive: the transport started for member `id`
holds it) and the URL directory `dir` (member `id`'s peer URLs). A sender gives each message's
bundle to `Send` (`netBundle`); the receiving transport calls its `Raft`'s `Process` with a fresh
copy of a message sent to it (`netRecv`), with the bundle. Generic in the payload so that D20 (b)'s
proposal ticket changes the server's instance (`srvNet`), not the axioms.

**The snapshot stream** (D22 S-i, 2026-10-19; `notes/decisions.md`, "D22 S-i carried out"). A
`MsgSnap` goes by `SendSnapshot`, never by `Send` (`netBundle` excludes it: rafthttp would post it
to the message handler, which saves no database file): a merged message (`snap.msgIs`) whose raft
message carries its bundle and whose reader streams a bbolt image of some `D` with the payload's
image certificate `N.img i D` at the snapshot's index `i` (`netSnapBundle`). The receiving
transport saves the stream before it calls `Process` (`SaveDBFrom`: a temporary file, synced,
renamed to `snapDBPath sd i`, `sd` its directory, unless a file of that index is there, which it keeps). A member's
**snapshot directory** is an invariant the receiver allocates and gives `Transport.Start`
(`snapDirInvH sd γd img Rm`, its contents `snapDirBody`, `snapDir_init`): the `.snap.db` files present (`M`, each with its
`fileAt`, the claim on its name in the tree's shared mode with the file, S5; until then the abstract `srvFileHolds`, and `□ img i D`) and the indices ever saved (`E`, a ghost map with persistent elements
`snapSaved γd i`), each saved index absent from `M` with the receiver's removal fact `Rm i`. The
transport only adds to it (a file it created, at an index absent from `M`); the receiver removes
from it (a file taken to be opened, `OpenSnapshotBackend`, or `ReleaseSnapDBs`'s files below a
released index), each removal with `Rm i`. `Process` of a `MsgSnap` gets `snapSaved γd i`
(`netRecv`): a file of its index was in the directory after the message arrived, so it is in `M`
still, or the receiver removed it (`Rm i`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Defs
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvSnapshot
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.FileDur
public import Perennial.Ghost.Token
public import Perennial.Ghost.GhostVar
public import Perennial.Ghost.DGhostVar
public import Perennial.GooseLang.NotCrashed
public import Proof.go_etcd_io.etcd.server.v3.storage.SnapHeld
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.SnapSlot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Defs
public import Spec.os.OpenFileTruncS
public import Proof.net.http.Boundary
public import Proof.go_etcd_io.raft.v3.InvNodeCtx
public import Proof.go_etcd_io.raft.v3.ApiVocab
public import Proof.go_etcd_io.raft.v3.InvPb
public import Proof.go_etcd_io.raft.v3.PbMessage
public import Proof.go_etcd_io.raft.v3.MsgOut
public import Perennial.Ghost.GhostMap
public import Perennial.Ghost.MonoNat
public import Perennial.Proof.ThreadPool

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

/-- **The most peers a member's transport serves** (2026-11-03, named by the final whole-`bootOk`
review's M2; the bound since rafthttp stage 6d, 2026-10-24): each peer's goroutines borrow eight of
`lgMu`'s reader slots, so `peersMax` peers borrow `2 ^ 16`. `NewServer`'s premise
(`rafthttp.bootCfg`).

**Interim value** (2026-12-28; `2 ^ 20` until then, `notes/specs-only/ledger.md`): no limit of the code's. What caps
it is the length proof of `strings.Join` in `membership.RaftCluster.String`, which joins the members' `%+v` texts:
Perennial's `strings.Join.spec` takes a result shorter than `2 ^ 61` bytes, and a text is known only to be shorter
than the address space (`2 ^ 47`). A bound on the boot members' names and URLs in the bootstrap contract would let it
go back up (`2 ^ 20` members of texts up to `2 ^ 40` bytes fit). -/
@[word_unfold] def peersMax : Nat := 2 ^ 13

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **What a message carries over the network** (see the file header). -/
structure NetPayload (GF : BundledGFunctors) [GooseExts] where
  P : MsgSt → IProp GF
  O : MsgSt → IProp GF
  once : MsgSt → Prop
  P_pers : ∀ st, Persistent (P st)
  dup : ∀ st, ¬ once st → ⊢ |==> O st
  /-- (raft-entsize §4, 2026-11-10) whether the messages are of bounded size (`msgSizeOk`): the
  size facts of the bundle, the frames and the received copy hold when `Sz` does (the server's: its
  cluster states a bound on proposed data, `γ.cl.maxData ≠ none`), and are vacuous otherwise -/
  Sz : Prop
  /-- (D22 S-i) what a snapshot message's database image `D` of index `i` carries (persistent):
  the sender's certificate, kept with the saved file in the receiver's directory -/
  img : w64 → backend.Data → IProp GF
  img_pers : ∀ i D, Persistent (img i D)
  /-- (2026-12-28) whether a member of the network may answer the lease handler's time-to-live path with a `200` or a
  `404` (`raftLeaseAns`): the members' peer handlers are served only in a network where it holds (the mux itself answers
  `404` where no lease handler is mounted). In a network where it does not, a forwarding member learns nothing from its
  peers (the one-member deployments, which serve no peer handler; `leaseTTLRow`). -/
  lans : Prop := True

def streamRegN : Namespace := nroot.@"rafthttp_stream_reg"

/-- A stream's type (`streamType`). -/
inductive StreamTy where
  | msgAppV2
  | message
  deriving DecidableEq

instance : Pos.Countable StreamTy :=
  .ofInjective (fun t => match t with | .msgAppV2 => 1 | .message => 2)
    (by intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide))

/-- **A stream connection's ghost names**: the reader's tokens `γw`, the type and the reader. -/
abbrev StreamKey := GName × StreamTy × w64

/-- **A network's names** (see the file header). (2026-10-23, rafthttp stage 6a, D39) `reg`: the
streams' registry (`Stream.lean`'s `streamRegInv`), one for the network, so that a member's
stream reader and its peer's stream handler agree on a connection. (#99, helper "http", 2026-12-19) `hkv`: what a
`200` of the member's peer handlers at `/members/hashkv` (`raftHkvPath`) claims of its body (`raftProto.resp`), the
extra answer knowledge of the member's other peer handlers, kept generic so that rafthttp names nothing of
etcdserver: the deployment's is the cluster's answer contract (`hkvBodyOk Hk`, etcdserver's `HashKVPeerDefs.lean`),
`netNames_alloc`'s nothing (`True`). -/
structure NetNames (GF : BundledGFunctors) [GooseExts] where
  N : NetPayload GF
  slots : GName
  dir : w64 → List GoString
  reg : GName
  hkv : http.HReq → List w8 → IProp GF := fun _ _ => iprop(True)

end defs

section defsG1
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **Member `id`'s slot** (exclusive): held by the transport started for `id`
(`Transport.Start`), so that one transport receives what is sent to `id`. -/
def netSlot (γn : NetNames GF) (id : w64) : IProp GF :=
  ghostMapElem γn.slots id (DFrac.own 1) ()

-- (2026-11-12, trace-check B4) `wireEq`, a received copy's agreement with the message sent, is in
-- raft's `PbMessage.lean` (imported above), beside the wire model that proves it.

end defsG1

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]


/-- **A message handed to `Send`**, with its bundle: read-only for good (the transport's writer
goroutines marshal it after `Send` returns), its persistent part and its one-shot part; (D22 S-i)
not a `MsgSnap`, which goes by `SendSnapshot` (`netSnapBundle`). (2026-10-22, D38a) With no
responses: what marshals (`MsgMarshals`), so that the receiver's copy has none either (`netRecv`).
(2026-10-24, rafthttp stage 6d) Of the sender `lid`: a `MsgApp` of raft's shape (`AppShape`) from
`lid`, what rafthttp's msgappv2 stream carries whole (raft's `isRaftMsg` says both of its messages).
(raft-entsize §4, 2026-11-10) Frozen at a content of `st` (`msgRoC`; its snapshot's conf state
without unknown fields), of bounded size when the payload says so (`N.Sz`): the content the
transport encodes, which the receiver decodes back (`proto.Unmarshal`'s D2). (2026-11-10, the
coordinator's decision) Of bounded size whatever the payload (until then only when `N.Sz`): the
transport's encoders need a bound, and the server's cluster bounds proposed data. -/
def netBundle (N : NetPayload GF) (lid : w64) (m : Loc) : IProp GF :=
  iprop(∃ st : MsgSt, msgOwn m DFrac.discard st ∗ (□ N.P st) ∗ N.O st ∗
    ⌜st.msg.Type' ≠ MsgSnap ∧ st.resps = [] ∧
      (st.msg.Type' = MsgApp → AppShape st ∧ st.msg.From' = lid)⌝ ∗
    ∃ c : MsgC, msgRoC m c ∗ ⌜c.model = st ∧ c.csUfNil ∧ msgSizeOk c⌝)

/-- **A message's content for the encoders** (persistent; raft-entsize §4, 2026-11-10): the
message `ml` frozen at a content of `st` without unknown fields in its snapshot's conf state, below
`2^47` bytes (what `swMsgBound` says, `msgSzC_swMsgBound`), and of bounded size when `Sz`
(`msgSizeOk`): one content for both, so that the bytes the encoders write are the encoding of a
content of bounded size, which the receiver decodes back (`proto.Unmarshal`'s D2). -/
def msgSzC (Sz : Prop) (ml : Loc) (st : MsgSt) : IProp GF :=
  iprop(∃ c : MsgC, msgRoC ml c ∗
    ⌜c.model = st ∧ c.csUfNil ∧ msgSize c < 2 ^ 47 ∧ (Sz → msgSizeOk c)⌝)

instance msgSzC_persistent (Sz : Prop) (ml : Loc) (st : MsgSt) :
    Persistent (msgSzC (GF := GF) Sz ml st) := by
  unfold msgSzC; infer_instance

/-- **A snapshot message handed to `SendSnapshot`** (D22 S-i): the raft message `ml` of the merged
message, a `MsgSnap` with a snapshot of index `i`, with its bundle (read-only for good, as
`netBundle`'s), and the right to read the merged message's reader `rc` (`readerStreams`), whose
complete streams are bbolt images of some `D` (`boltImage`) with the payload's certificate
`N.img i D` (for the server, `srvImage`: the committed state through `i`). (raft-entsize [r3c],
2026-11-10) Frozen at a content below `2^47` bytes (`msgSzC False`, `swMsgBound`'s meaning): what
the envelope's encoder needs (`createSnapBody`), derived by the sender
(`createMergedSnapshotMessage`; until then the deleted axiom `swMsgBound_phys`'s). (#88, the fix of
`SaveDBFrom`'s receipt) The images' txid is at most `T`, in the reader's contract itself
(`boltImageLe bs T`), with the receipt `⧖ T` of the sender's read transaction (`newSnapshotReaderCloser`):
what the receiver's `SaveDBFrom` takes for the saved file's receipt (`snapSReq`). -/
def netSnapBundle (N : NetPayload GF) (ml : Loc) (rc : GoInterface) : IProp GF :=
  iprop(∃ (st : MsgSt) (sn : SnapshotM) (D : backend.Data) (T : Nat), msgOwn ml DFrac.discard st ∗
    msgSzC False ml st ∗
    (□ N.P st) ∗ N.O st ∗ ⌜st.msg.Type' = MsgSnap ∧ st.snap = some sn ∧ st.resps = []⌝ ∗
    ⧖ T ∗ backend.readerStreams rc (fun bs => backend.boltImage bs D ∧ backend.boltImageLe bs T) ∗
    □ N.img sn.Metadata'.Index' D)

/-! ### A member's snapshot directory (D22 S-i; see the file header) -/

/-- The namespace of a member's snapshot directory. -/
def snapDirN : Namespace := nroot .@ "rafthttp_snap_dir"

/-- (2026-12-28) **The namespace of the snapshot directory's invariant at the pin name `γh`**, under `snapDirN`: two
pin names of one directory have disjoint namespaces, so both invariants open at once, and their contents exclude each
other (`snapDirInvG_agree`): the pin's name is the directory's, and shares held apart join (`snapDirShr_join`). -/
abbrev snapDirNh (γh : GName) : Namespace := snapDirN .@ γh

/-- **The index `i` was saved** in the directory of names `γd` (persistent): a `.snap.db` file of
index `i` was there at some point. -/
def snapSaved (γd : GName) (i : w64) : IProp GF := ghostMapElem γd i DFrac.discard ()

instance snapSaved_persistent (γd : GName) (i : w64) :
    Persistent (snapSaved (GF := GF) γd i) := by
  unfold snapSaved; infer_instance

/-- **The names of the snapshot files of every index, free, after every crash too** (S5, 2026-11-18;
D6-T6, 2026-11-25: `backend.fileFreeDur`, the name free in every crash, in place of `backend.fileFree`):
the claim on the name of each index's database snapshot (`p i`), naming no file, for a finite map `F` of
indices that has every index (`w64` is finite): what a fresh data directory's snapshot directory has
(`bootOk`'s, a premise; `bootstrapSnapshot` carves it from the new directory, whose `mkdir` its
`TouchDirAll` committed). -/
def snapFreeAll (p : w64 → GoString) : IProp GF :=
  iprop(∃ F : GMap w64 Unit, ⌜∀ i, F.lookup i ≠ none⌝ ∗ [∗map] i ↦ _x ∈ F, backend.fileFreeDur (p i))

/-- (hNS H3, 2026-12-07) **`snapFreeAll` at the fraction `q` of each name's claim** (`backend.fileFreeDurQ`): what a
first start's crash-mode `bootstrap` gives code (`bootOkK`'s crash-mode `Hsfree`), the keep slot's data row keeping the
other half of the snapshot directory's claims. `snapFreeAll` is `q = 1` (`snapFreeAll_Q`, `rfl`). -/
def snapFreeAllQ (p : w64 → GoString) (q : Qp) : IProp GF :=
  iprop(∃ F : GMap w64 Unit, ⌜∀ i, F.lookup i ≠ none⌝ ∗ [∗map] i ↦ _x ∈ F, backend.fileFreeDurQ (p i) q)

theorem snapFreeAll_Q (p : w64 → GoString) : snapFreeAll (GF := GF) p = snapFreeAllQ p 1 := rfl

/-- **A file of the snapshot directory `sd` at index `i`, holding `D`** (D6-T6, 2026-11-25): durable
(`backend.fileAtDurS`: its bytes and its name survive every crash) when its index is saved (`E`), linked
but not yet durable (`backend.fileAtPend`: its bytes durable, its name maybe not, `SaveDBFrom` between its
`os.Link` and its directory sync) otherwise; settled in both arms since (iii′)'s pending arm (coordinator-E #50
7439731848, 2026-12-05: `fileAtPend` over `bbolt.fileHoldsMDurS`). ((iii′), B4-R R4, 2026-12-05; etcd-grove-03 #50 7439081520, coordinator-E
7439045295) A saved file is settled too (`fileAtDurS`, `bbolt.fileHoldsMDurS`: no sync cut, its crash sizes known):
`SaveDBFrom` creates it (`os.CreateTemp`, so `cut = none`) and syncs it with its bytes (`Fsync`, `xs := some [size]`)
before its link, and a crash leaves a durable file so (`backend.fileHoldsMDurS_crash`); until then `fileAtDur`. -/
def snapFileAt (sd : GoString) (E : GMap w64 Unit) (i : w64) (D : backend.Data) : IProp GF :=
  iprop((⌜E.lookup i ≠ none⌝ ∗ backend.fileAtDurS (snap.snapDBPath sd i) D) ∨
    (⌜E.lookup i = none⌝ ∗ backend.fileAtPend (snap.snapDBPath sd i) D))

/-- **The snapshot directory `sd`'s contents** (see the file header; D6-T6 rounds 2-4, 2026-11-24/25,
`notes/etcd-dist-d6.md` §T6): the files present `M` (`snapFileAt`), each holding its data with its
certificate (`img`); the indices saved `E` (`snapSaved`, the ghost map `γd`), whose files are durable:
**saved means durable** (`SaveDBFrom`'s ghost steps: at its `os.Link` the index joins `M` only, the
file pending; at its directory sync, and at a kept file after that branch's sync, it joins `E`); a saved
index not in `M` has the receiver's removal fact `Rm i` (`ReleaseSnapDBs` removing a file of `M` gives
`Rm i` and, the file pending, adds its index to `E`: a removal is not durable before a sync of the
directory, so a crash may bring the file back, which `Rm i` then covers; `nonissues/
etcd-snapdb-removed-before-dirsync.md`); the names of the indices in neither, free in every crash
(`backend.fileFreeDur`), one claim each (`F`, exactly those indices). (2026-12-28) A saved index not in `M` is taken
(`T`, the ghost map `γt`: its slot held or moved, `takenSlot`) or gone (`G`, `takenGone`, with the removal fact), not
both; either way the directory keeps a claim on the name (`SnapSlot.lean`). Until then it kept only `Rm i`, which a
taker had to make at the take, before Go's directory stopped listing the file. -/
@[no_expose] def snapDirBody (sd : GoString) (γd γt : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : SnapRel GF) : IProp GF :=
  iprop(∃ (M : GMap w64 backend.Data) (E F G : GMap w64 Unit) (T : GMap w64 TakeSt),
    ghostMapAuth γd 1 E ∗ ghostMapAuth γt 1 T ∗
    ⌜∀ i, F.lookup i ≠ none ↔ (E.lookup i = none ∧ M.lookup i = none)⌝ ∗
    ⌜∀ i, (T.lookup i ≠ none ∨ G.lookup i ≠ none) ↔ (E.lookup i ≠ none ∧ M.lookup i = none)⌝ ∗
    ⌜∀ i, T.lookup i ≠ none → G.lookup i = none⌝ ∗
    ([∗map] i ↦ D ∈ M, snapFileAt sd E i D ∗ □ img i D) ∗
    ([∗map] i ↦ _x ∈ F, backend.fileFreeDur (snap.snapDBPath sd i)) ∗
    ([∗map] i ↦ st ∈ T, takenSlot sd img Rm i st) ∗
    ([∗map] i ↦ _x ∈ G, takenGone sd Rm i) ∗
    □ (∀ i, ⌜E.lookup i ≠ none⌝ → snapSaved γd i))

/-- **A restart's prefix is done** (persistent; F1 option 2, 2026-12-04, #50 7422122844, approved by
coordinator-E 7420468359 and etcd-grove-03 7422252074): the ghost name `γl`'s token discarded. While a restart's
prefix (`bootstrapSnapshot`'s `TouchDirAll` and `RemoveMatchFile`s) cleans the snapshot directory it holds `γl`'s whole
token (`snapDirPre`), which this excludes (`snapDirOpen_excl`): so a holder of the open handle `snapDirInvH` never
meets the invariant in its pinned state. (row 6b-2, 2026-12-19, #98 7857031620) A Boolean marker: the prefix's end is
`γl` at `true`, discarded; while the prefix runs, `γl` is at `false`, its halves held by the prefix (`snapDirPre`) and
by the caller's crash home of the defragmentation names (codex-1's gate), and the disagreement `true ≠ false` is the
exclusion. -/
def snapDirOpen (γl : GName) : IProp GF := dghostVar γl DFrac.discard true

instance snapDirOpen_persistent (γl : GName) : Persistent (snapDirOpen (GF := GF) γl) := by
  unfold snapDirOpen; infer_instance

/-- **The snapshot directory's leftover probe file** (F1 option 2, phase B, 2026-12-04, ledger): at the claim's history
`h`, `.touch` names no regular file, or names the file `i`, held whole (`trFile i False`: what a crash between an
earlier `IsDirWriteable`'s `WriteFile` and `Remove` leaves; `bootFs.restartDir`'s form). What the prefix's handle
`snapDirPre` holds beside the pin, for `TouchDirAll`'s `O_TRUNC` open of it. -/
def snapTouchOwn (h : Fs.NamesH) : IProp GF :=
  backend.onFs iprop(⌜∀ i, h.cur !! go!".touch" ≠ some (.file i)⌝ ∨
    ∃ i, ⌜h.cur !! go!".touch" = some (.file i)⌝ ∗ trFile i False)

/-- The probe file depends on the history only through what `.touch` names. -/
theorem snapTouchOwn_congr (h h' : Fs.NamesH) (e : h'.cur !! go!".touch" = h.cur !! go!".touch") :
    snapTouchOwn (GF := GF) h ⊢ snapTouchOwn h' := by
  unfold snapTouchOwn; rw [e]

/-- No probe file: `.touch` names no regular file. -/
theorem snapTouchOwn_none (ne : (backend.theFs GF).isSome) (h : Fs.NamesH)
    (e : ∀ i, h.cur !! go!".touch" ≠ some (.file i)) : ⊢ snapTouchOwn (GF := GF) h := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 ne
  unfold snapTouchOwn
  rw [backend.onFs_some hc]
  ileft; ipureintro; exact e

/-- **The snapshot directory's pin** (2026-12-28): `none` while the directory is open to its writers (`SaveDBFrom`,
`ReleaseSnapDBs`), `some (J, h)` while a restart's prefix, after a crash or a graceful stop, pins the claim at the
directory `J` and history `h`. -/
abbrev SnapPinSt : Type := Option (Fs.Ino × Fs.NamesH)

/-- **A tracked share of the open snapshot directory** (2026-12-28; exclusive in its fraction): a part of the pin's half
outside the invariant, at the open value. -/
def snapDirTrk (γh : GName) (q : Qp) : IProp GF := ghostVar γh q (none : SnapPinSt)

instance snapDirTrk_timeless (γh : GName) (q : Qp) : Timeless (snapDirTrk (GF := GF) γh q) := by
  unfold snapDirTrk; infer_instance

/-- The namespace of `snapDirKept`. -/
def snapKeptN : Namespace := nroot .@ "snap_dir_kept"

/-- **The directory stays open for this process's life** (persistent; 2026-12-28): the pin's outside half put away in an
invariant for good, so that nobody pins the directory again. A server started after a crash has it: its stop gives no
image to restart from in process (the next start is another crash's). -/
def snapDirKept (γh : GName) : IProp GF := inv snapKeptN (snapDirTrk γh (1 : Qp).half)

instance snapDirKept_persistent (γh : GName) : Persistent (snapDirKept (GF := GF) γh) := by
  unfold snapDirKept; infer_instance

/-- **A share of the open snapshot directory** (2026-12-28): what a call that writes the directory holds for its whole
run and gives back: a part of the pin's outside half (`snapDirTrk`, exclusive in its fraction), or the knowledge that the
directory is never pinned again (`snapDirKept`). The outside parts add up to `1/2`; the invariant's open arm holds the
other half. Either way the claim is not pinned (`none ≠ some _`) while the call runs, so no restart's prefix cleans the
directory; whoever collects the parts, one of them tracked, pins it (`snapDirG_pin`). -/
def snapDirShare (γh : GName) (q : Qp) : IProp GF := iprop(snapDirTrk γh q ∨ snapDirKept γh)

/-- **A directory kept open for good is never pinned** (2026-12-28): the invariant's pinned arm (`snapDirInvK`'s first)
holds the pin's half `some (J, h)`, which no outside half at `none` agrees with. So whoever opens the invariant beside
`snapDirKept γh` finds the open arm. -/
theorem snapDirKept_not_pinned (γh : GName) (p : Fs.Ino × Fs.NamesH) (E : CoPset) (hE : (↑snapKeptN : CoPset) ⊆ E) :
    snapDirKept (GF := GF) γh ∗ ghostVar γh (1 : Qp).half (some p : SnapPinSt) ⊢ |={E}=> False := by
  unfold snapDirKept
  iintro ⟨#Hk, Hp⟩
  imod inv_acc hE $$ Hk with ⟨>Ho, -⟩
  iunfold snapDirTrk at Ho
  ihave %Heq := ghostVar_agree _ _ _ _ _ $$ Hp Ho
  cases Heq

theorem snapDirTrk_share (γh : GName) (q : Qp) : snapDirTrk (GF := GF) γh q ⊢ snapDirShare γh q := by
  unfold snapDirShare; iintro H; ileft; iexact H

theorem snapDirKept_share (γh : GName) (q : Qp) : snapDirKept (GF := GF) γh ⊢ snapDirShare γh q := by
  unfold snapDirShare; iintro H; iright; iexact H

/-- Shares split and join. -/
theorem snapDirShare_split (γh : GName) (q1 q2 : Qp) :
    snapDirShare (GF := GF) γh (q1 + q2) ⊣⊢ snapDirShare γh q1 ∗ snapDirShare γh q2 := by
  have hf := (ghostVar_fractional (GF := GF) γh (none : SnapPinSt)).fractional q1 q2
  unfold snapDirShare snapDirTrk
  constructor
  · iintro (H | #H)
    · icases hf.1 $$ H with ⟨H1, H2⟩
      isplitl [H1]
      · ileft; iexact H1
      · ileft; iexact H2
    · isplitr
      · iright; iexact H
      · iright; iexact H
  · iintro ⟨(H1 | #H1), (H2 | #H2)⟩
    · ileft; iapply hf.2; iframe H1 H2
    · iright; iexact H2
    · iright; iexact H1
    · iright; iexact H1

/-- A share in two halves. -/
theorem snapDirShare_half (γh : GName) (q : Qp) :
    snapDirShare (GF := GF) γh q ⊣⊢ snapDirShare γh q.half ∗ snapDirShare γh q.half := by
  have h := snapDirShare_split (GF := GF) γh q.half q.half
  rw [Qp.half_add_half] at h
  exact h

/-- **The snapshot directory `sd`'s invariant, its crash token `γk`** (see the file header): the
directory's right (`snap.snapDirOwnAt` at its claim's directory `J` and history `h`) and its contents
(`snapDirBody`), or, once the crash law has
taken the contents (`snapDir_crash_law_holds`, `rafthttp/SnapDirCrash.lean`), the generation's
`crashed` with the token `γk` (the WAL's shape, `walInv`): a thread of the running generation, which
holds `notCrashed`, finds the contents (`snapDir_take`). (restart S6a, M1, approved by the user
2026-11-13 via etcd-grove-81; claim #34, 2026-11-23, approved by the owner via the coordinator) The
right is the claim on every other name of the directory, held here for good, so that no one else
creates a file under a non-canonical `.snap.db` or a `tmp*` name there (what `ReleaseSnapDBs` removes and
`SaveDBFrom` writes its temporary file under) and every invariant the snapshot axioms take over these
paths is this one. (wal-link L2, T1, decided by etcd-grove-03, 2026-11-17: sealed. Its laws are
`snapDir_init`, the take `snapDir_take`, which hands out no `fileHolds`, only the sealed
`storage.snapHeld`, and the crash law; the snapshot axioms (`SaveDBFrom`, `ReleaseSnapDBs`,
`storage.Release`) take its handle `snapDirInvH` whole. Until then a client could take a file out with
its `fileHolds` and keep it across a `Release` that Go, listing the directory, removes it in:
`notes/axiom-review/releasesnapdbs.md`.) (wal-link, 2026-11-19, approved by the user via
etcd-grove-03: over the directory string `sd`: `notes/snapdir-crossworld.md`.)

(F1 option 2, 2026-12-04, #50 7422122844; approved by coordinator-E 7420468359 and etcd-grove-03 7422252074) Beside the
right, an arm over the ghost names `γh γl`: half of the ghost variable `γh` at the right's `(J, h)`, which **pins** the
claim's history while a restart's prefix, holding the other half (`snapDirPre`), steps the claim inside the
invariant (no one else can log on it in between: the shared mode's writes need the history below the call's start,
across the call); or the prefix's end (`snapDirOpen γl`, persistent), after which the history is free again for the
snapshot axioms, whose handle `snapDirInvH` carries `snapDirOpen γl`. The claim never leaves the invariant, so a crash
during the prefix is a crash (`snapDir_crash.law` ignores the arm and allocates the next generation's pinned).
(row 6b-2, 2026-12-19, #98 7857031620) The open arm's claim omits the defragmentation's temporary names
(`snap.snapDirOwnAtC`): at the prefix's end they go to the caller's crash home (`snapDirPre`'s `snapDirPublish`).

(2026-12-28) **The pin says which arm**: `γh`'s half is at `none` in the open arm, whose writers each hold a share
(`snapDirShare`), and at `some (J, h)` in the pinned one. A graceful restart's prefix, having collected every share,
pins the directory again (`snapDirG_pin`, `SnapDirRepin.lean`), putting the defragmentation's names back into the claim.
The open arm keeps the leftover probe file (`snapTouchOwn`), which the prefix's `TouchDirAll` needs. -/
@[no_expose] def snapDirInvK (sd : GoString) (γd γt γk γl γh : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : SnapRel GF) : IProp GF :=
  iprop((∃ (J : Fs.Ino) (h : Fs.NamesH),
      (snap.snapDirOwnAt (snap.snapDBPath sd) J h ∗ ghostVar γh (1 : Qp).half (some (J, h) : SnapPinSt)) ∨
      (snap.snapDirOwnAtC (snap.snapDBPath sd) J h ∗ snapDirOpen γl ∗
        ghostVar γh (1 : Qp).half (none : SnapPinSt) ∗ snapTouchOwn h)) ∗
    (snapDirBody sd γd γt img Rm ∨ crashed (hC := hG.goose_localGS.goose_crashGS) ∗ token γk))

omit sem in
/-- Opening the snapshot directory's invariant with all of `snapDirN` (its namespace is `snapDirNh γh`). -/
theorem snapDirInv_acc (γh : GName) {E : CoPset} {P : IProp GF} (hE : (↑snapDirN : CoPset) ⊆ E) :
    inv (snapDirNh γh) P ⊢ |={E, E \ ↑snapDirN}=> ▷ P ∗ (▷ P ={E \ ↑snapDirN, E}=∗ True) := by
  have hs : (↑(snapDirNh γh) : CoPset) ⊆ ↑snapDirN := nclose_subseteq _ _
  iintro #Hi
  imod inv_acc (CoPset.subseteq_trans hs hE) $$ Hi with ⟨HP, Hcl⟩
  have hd : E \ (↑snapDirN : CoPset) ⊆ E \ ↑(snapDirNh γh) := by
    intro p hp
    have hp := Iris.Std.LawfulSet.mem_diff.1 hp
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨hp.1, fun h => hp.2 (hs p h)⟩
  iapply fupd_mask_intro hd
  iintro Hback
  iframe HP
  iintro HP
  imod Hback with -
  iapply Hcl $$ HP

/-- **The snapshot directory `sd`'s invariant** (persistent; D6-T6 round 3, 2026-11-24, the lead's
decision: an existential handle, in place of `snapDirInvH …`): the invariant at some
crash token. What every holder but the crash frame has (the snapshot axioms', `Transport.Start`'s, the
apply thread's). (F1 option 2, 2026-12-04, #50 7422122844) With the prefix's end, `snapDirOpen γl`: the open handle.
(2026-12-28) At the pin's ghost name `γh`, which a writer's share is at (`snapDirShare γh q`); the handle alone does not
exclude a graceful restart's prefix, a share does. -/
def snapDirInvG (sd : GoString) (γd γh : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : SnapRel GF) : IProp GF :=
  iprop(∃ γt γk γl : GName, inv (snapDirNh γh) (snapDirInvK sd γd γt γk γl γh img Rm) ∗ snapDirOpen γl)

instance snapDirInvG_persistent (sd : GoString) (γd γh : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : SnapRel GF) : Persistent (snapDirInvG (GF := GF) sd γd γh img Rm) := by
  unfold snapDirInvG; infer_instance

/-- `snapDirInvG` at some pin name: what a holder that writes nothing in the directory needs. -/
def snapDirInvH (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : SnapRel GF) : IProp GF :=
  iprop(∃ γh : GName, snapDirInvG sd γd γh img Rm)

instance snapDirInvH_persistent (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : SnapRel GF) : Persistent (snapDirInvH (GF := GF) sd γd img Rm) := by
  unfold snapDirInvH; infer_instance

/-- **The snapshot directory's invariant, bare** (persistent; F1 option 2, 2026-12-04, #50 7422122844): the handle
without the prefix's end, what the restart chain has before its prefix has cleaned (the revival's take, the torn
law's input, `recoverSnapshot`'s, the restart backend's): it lets its holder take a file (`snapDir_take`), not step
the claim. -/
def snapDirInvB (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : SnapRel GF) : IProp GF :=
  iprop(∃ γt γk γl γh : GName, inv (snapDirNh γh) (snapDirInvK sd γd γt γk γl γh img Rm))

instance snapDirInvB_persistent (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : SnapRel GF) : Persistent (snapDirInvB (GF := GF) sd γd img Rm) := by
  unfold snapDirInvB; infer_instance

/-- (row 6b-2) The namespace of the defragmentation names' crash home (codex-1's `tmpGate`/`tmpRow` invariant;
`defragTmpN` is this). Disjoint from `snapDirN` and `Fs.osShN`. -/
def snapTmpN : Namespace := nroot .@ "defrag_tmp"

/-- (row 6b-2, 2026-12-19) **The restart prefix's publication of the defragmentation names**: the caller's
obligation, held by the pinned prefix (`snapDirPre`) at its directory `J` and marker `γl`. At any mask holding
`snapTmpN` and the file system's shared namespace, given the prefix's half of the pending marker (`γl` at `false`)
and the pinned claim's names as the prefix's cleanup left them (`snapDirNamesX snapDirNames J h`, every name but
the snapshot files'), it gives:
- the persistent open marker `snapDirOpen γl`;
- the caller's capability `C`;
- the claim without the defragmentation names (`backend.defragTmpList`) at some history, which the invariant's open
  arm holds (`snapDirOwnAtC`).

It is applied once, in the ghost step that ends the prefix (`snapDirPre_open`), with the snapshot directory's
invariant open. So the defragmentation names never leave an invariant: the step that takes them from `snapDirInvK`'s
pinned arm hands them to the caller's crash home in the same step.

**What a producer instantiates.** The crash law's and `snapDirRaw_alloc`'s producers take
`C := tmpCell (L := the generation) sd`, codex-1's ticket for the first `CreateTemp`, and prove this from
`tmpGate_prepare` (§2).

`h` is universally quantified: the prefix's cleanup steps the history, and the obligation must hold at the history
the prefix ends at. `J` is the pin's directory, which no step changes. -/
def snapDirPublish (sd : GoString) (J : Fs.Ino) (γl : GName) (C : IProp GF) : IProp GF :=
  iprop(∀ (E : CoPset) (h : Fs.NamesH), ⌜↑snapTmpN ⊆ E⌝ -∗ ⌜↑Fs.osShN ⊆ E⌝ -∗
    dghostVar γl (DFrac.own (1 : Qp).half) false -∗ snap.snapDirNamesX snap.snapDirNames J h ={E}=∗
      snapDirOpen γl ∗ C ∗ ∃ h' : Fs.NamesH, ⌜h'.cur !! go!".touch" = h.cur !! go!".touch"⌝ ∗
        snap.snapDirNamesX (snap.snapDirNames ++ backend.defragTmpList) J h')

/-- **The snapshot directory's invariant, as a restart's prefix holds it** (exclusive; F1 option 2, 2026-12-04, #50
7422122844): the invariant, the pin's other half at the claim's `(J, h)` and half of `γl`'s pending marker (at
`false`; the other half is in the caller's crash home, codex-1's `tmpGate`), so that the invariant's arm is the pin
(`snapDirOpen_excl`, by disagreement with `snapDirOpen γl`'s `true`) and the claim's history is `h` until the prefix
ends (`snapDirPre_open`). What a crash gives the next generation (`snapDir_crash.law`), for `bootstrapSnapshot`'s
restart arm (`bootstrapSnapDirClean.spec`). (F1 option 2, phase B, 2026-12-04, ledger) With the leftover probe file
(`snapTouchOwn h`): a `.touch` the claim's history `h` names as a regular file is held whole, as `bootFs.restartDir`'s,
so that the prefix's `TouchDirAll` can truncate it.

(row 6b-2, 2026-12-19, #98 7857031620, 7857093978) **With the caller's publication of the defragmentation names**
(`snapDirPublish sd J γl C`). At the prefix's end the invariant's arm becomes the open one, whose claim omits
`backend.defragTmpList` (`snapDirOwnAtC`). The prefix hands those names, in the same ghost step, to the caller's
obligation, which puts them in the caller's crash home and gives back `snapDirOpen γl` and the capability `C`
(`snapDirPre_open`). **How it is allocated** (the crash law `snapDir_crash_law_holds`, `snapCrash.snapDirRaw_alloc`):
1. From the fresh claim of the new generation (`snapDirOwnRaw`), with `osInv`, `osSharedInv R`, the path share
   `osPathS R sd (own q) J`, the call share `osCallPerm (callKey R sd) qc`, and a fresh `dghostVar γl (own 1) false`,
   codex-1's `tmpGate_prepare` gives:
   - half of the path and call shares (back to the claim for `snapDirOwnAt`);
   - the boxed crash reader `□ (snapDirOpen γl -∗ snapCrash.tmpAccess L sd)` (to the crash frame, beside
     `snapDirKeep`, through `keepInput_split`);
   - the half marker;
   - `tmpPublish L sd J γl`, which is this obligation at `C := tmpCell L sd`.

   Its invariant `inv snapTmpN (tmpGate L J γl γ)` is allocated there, inactive (the gate's half of the marker), with
   the full idle ticket `ghostVar γ 1 none` captured by the continuation.
2. The pinned `snapDirInvK` is allocated over the rest, as today.

The capability `C` is thus built only from the caller's own resources: a quarter of its path share, half of its call
share, the gate invariant (activated into `inv snapTmpN (tmpRow L J γ)`), and the idle half-ticket the publication's
`tmpGate_open` leaves. Nothing about the names is minted. -/
def snapDirPre (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : SnapRel GF) (C : IProp GF) : IProp GF :=
  iprop(∃ (γt γk γl γh : GName) (J : Fs.Ino) (h : Fs.NamesH), inv (snapDirNh γh) (snapDirInvK sd γd γt γk γl γh img Rm) ∗
    ghostVar γh (1 : Qp).half (some (J, h) : SnapPinSt) ∗ dghostVar γl (DFrac.own (1 : Qp).half) false ∗ snapTouchOwn h ∗
    snapDirPublish sd J γl C)

/-- **The snapshot directory's invariant with its crash token** (exclusive; D6-T6): what the crash frame
keeps (`snapDir_init` gives it; the crash law takes it at the old generation and gives it at the new). -/
def snapDirKeep (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : SnapRel GF) : IProp GF :=
  iprop(∃ γt γk γl γh : GName, inv (snapDirNh γh) (snapDirInvK sd γd γt γk γl γh img Rm) ∗ token γk)

/-- The bare handle of a kept invariant. (F1 option 2, 2026-12-04) The bare one (`snapDirInvB`): the keep has no
prefix's end. -/
theorem snapDirKeep_handle (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : SnapRel GF) :
    snapDirKeep (GF := GF) sd γd img Rm ⊢ snapDirInvB sd γd img Rm ∗ snapDirKeep sd γd img Rm := by
  unfold snapDirKeep snapDirInvB
  iintro ⟨%γt, %γk, %γl, %γh, #Hi, Ht⟩
  isplitr
  · iexists γt, γk, γl, γh; iexact Hi
  · iexists γt, γk, γl, γh; iframe Hi Ht

/-- The open handle's bare one (F1 option 2). -/
theorem snapDirInvH_bare (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : SnapRel GF) :
    snapDirInvH (GF := GF) sd γd img Rm ⊢ snapDirInvB sd γd img Rm := by
  unfold snapDirInvH snapDirInvB
  iintro ⟨%γh, H⟩
  iunfold snapDirInvG at H
  icases H with ⟨%γt, %γk, %γl, #Hi, -⟩
  iexists γt, γk, γl, γh; iexact Hi

/-- The prefix's handle's bare one (F1 option 2), keeping the prefix's. -/
theorem snapDirPre_bare (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : SnapRel GF) (C : IProp GF) :
    snapDirPre (GF := GF) sd γd img Rm C ⊢ snapDirInvB sd γd img Rm ∗ snapDirPre sd γd img Rm C := by
  unfold snapDirPre snapDirInvB
  iintro ⟨%γt, %γk, %γl, %γh, %J, %h, #Hi, Hh, Hl, Ht, Hp⟩
  isplitr
  · iexists γt, γk, γl, γh; iexact Hi
  · iexists γt, γk, γl, γh, J, h; iframe Hi Hh Hl Ht Hp

/-- (F1 option 2, 2026-12-04) **The bare handle from either handle** (the prefix's or the open one), which is kept: what
a restart's image and `bootstrap`'s restart contracts hold. -/
theorem snapDirPreOr_bare (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : SnapRel GF) (C : IProp GF) :
    snapDirPre (GF := GF) sd γd img Rm C ∨ snapDirInvH sd γd img Rm ⊢
      snapDirInvB sd γd img Rm ∗ (snapDirPre sd γd img Rm C ∨ snapDirInvH sd γd img Rm) := by
  iintro (H | #H)
  · icases snapDirPre_bare sd γd img Rm C $$ H with ⟨#Hb, H⟩
    iframe Hb
    ileft; iexact H
  · ihave #Hb := snapDirInvH_bare sd γd img Rm $$ H
    iframe Hb
    iright; iexact H

/-- (row 6b-2) The defragmentation names' namespace is outside the snapshot directory's. -/
theorem snapTmpN_snapDirN : (↑snapTmpN : CoPset) ⊆ ⊤ \ ↑snapDirN := by
  unfold snapTmpN snapDirN
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨CoPset.mem_full, fun h => ndot_ne_disjoint nroot (by decide : "defrag_tmp" ≠ "rafthttp_snap_dir") p ⟨hp, h⟩⟩

/-- (row 6b-2) The file system's shared namespace is outside the snapshot directory's. -/
theorem osShN_snapDirN_top : (↑Fs.osShN : CoPset) ⊆ ⊤ \ ↑snapDirN := by
  unfold Fs.osShN snapDirN
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨CoPset.mem_full, fun h => ndot_ne_disjoint nroot (by decide : "osfsShared" ≠ "rafthttp_snap_dir") p ⟨hp, h⟩⟩

/-- **The prefix's marker excludes the prefix's end** (F1 option 2; row 6b-2, 2026-12-19: by disagreement of the
Boolean marker): a holder of the open handle (`snapDirOpen γl`, `true`) and of a half of the prefix's pending marker
(`false`) are never both. -/
theorem snapDirOpen_excl (γl : GName) :
    snapDirOpen (GF := GF) γl ∗ dghostVar γl (DFrac.own (1 : Qp).half) false ⊢ False := by
  unfold snapDirOpen
  iintro ⟨Ho, Hl⟩
  ihave %he := dghostVar_agree γl true DFrac.discard false (DFrac.own (1 : Qp).half) $$ Ho Hl
  cases he

/-- (row 6b-2) `snap.snapDirNamesX` is timeless: what crosses the later at the prefix's end. -/
instance snapDirNamesX_timeless (xs : List GoString) (J : Fs.Ino) (h : Fs.NamesH) :
    Timeless (snap.snapDirNamesX (GF := GF) xs J h) := by
  unfold snap.snapDirNamesX
  rcases hc : backend.theFs GF with _ | c
  · rw [backend.onFs_none hc]; infer_instance
  · rw [backend.onFs_some hc]; letI := c.S; letI := c.ok; letI := c.has; infer_instance

/-- (row 6b-2) **`snapDirOwnAtX`'s name part, and the way back**: the claim gives its names (`snapDirNamesX xs J h`)
and, for the names of any `ys` at any history, the claim over `ys` with the same invariants and path and call shares
(`tmpGate_release`'s `Hback` shape). -/
theorem snapDirOwnAtX_names (xs : List GoString) (sd : GoString) (J : Fs.Ino) (h : Fs.NamesH) :
    snap.snapDirOwnAtX (GF := GF) xs (snap.snapDBPath sd) J h ⊢ snap.snapDirNamesX xs J h ∗
      ∀ (ys : List GoString) (h' : Fs.NamesH), snap.snapDirNamesX ys J h' -∗
        snap.snapDirOwnAtX ys (snap.snapDBPath sd) J h' := by
  unfold snap.snapDirOwnAtX snap.snapDirNamesX
  cases hc : backend.theFs GF with
  | none =>
    simp only [backend.onFs_none hc]
    iintro H; iexfalso; iexact H
  | some c =>
    simp only [backend.onFs_some hc]
    iintro ⟨%d, %R, %q, %qc, %n, %hp, #Hos, #Hsi, Hp, Hc, Hn, #Hlb, %hnd, %hshort⟩
    isplitl [Hn]
    · iexists n; iframe Hn Hlb; ipureintro; exact ⟨hnd, hshort⟩
    iintro %ys %h' ⟨%n', Hn', #Hlb', %hnd', %hshort'⟩
    iexists d, R, q, qc, n'
    iframe Hos Hsi Hp Hc Hn' Hlb'
    ipureintro; exact ⟨hp, hnd', hshort'⟩

/-- (row 6b-2) `snapDirOwnAtX_names` at `snapDirOwnAt` (`snapDirOwnAtX snapDirNames`, `rfl`). -/
theorem snapDirOwnAt_names (sd : GoString) (J : Fs.Ino) (h : Fs.NamesH) :
    snap.snapDirOwnAt (GF := GF) (snap.snapDBPath sd) J h ⊢ snap.snapDirNamesX snap.snapDirNames J h ∗
      ∀ (ys : List GoString) (h' : Fs.NamesH), snap.snapDirNamesX ys J h' -∗
        snap.snapDirOwnAtX ys (snap.snapDBPath sd) J h' :=
  snapDirOwnAtX_names snap.snapDirNames sd J h

/-- **The prefix's end** (F1 option 2, 2026-12-04, #50 7422122844; row 6b-2, 2026-12-19, #98 7857031620): the prefix's
handle gives the open one and the caller's capability `C`. In one ghost step with the snapshot directory's invariant
open: the open arm is refuted (`snapDirOpen_excl`'s disagreement), the pin agreed, the pinned claim's names
(timeless) taken across the later, the caller's publication fired at `E \ snapDirN` (it gives `snapDirOpen γl`, `C`
and the names without `backend.defragTmpList`), and the invariant closed in its open arm over the rest of the claim.
No later credit. -/
theorem snapDirPre_openG (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF)
    (C : IProp GF) (E : CoPset) (hE : ↑snapDirN ⊆ E) (hT : ↑snapTmpN ⊆ E \ ↑snapDirN)
    (hS : ↑Fs.osShN ⊆ E \ ↑snapDirN) :
    snapDirPre (GF := GF) sd γd img Rm C ⊢ |={E}=>
      (∃ γh : GName, snapDirInvG sd γd γh img Rm ∗ snapDirTrk γh (1 : Qp).half) ∗ C := by
  unfold snapDirPre
  iintro ⟨%γt, %γk, %γl, %γh, %J, %h, #Hinv, Hpin, Hl, Hto, Hpub⟩
  imod snapDirInv_acc γh hE $$ Hinv with ⟨Hi, Hclose⟩
  ihave Hcut : ▷ (snapDirOpen γl ∨ (snap.snapDirNamesX snap.snapDirNames J h ∗
      (ghostVar γh (1 : Qp).half (some (J, h) : SnapPinSt) ∗
        ghostVar γh (1 : Qp).half (some (J, h) : SnapPinSt)) ∗
      (∀ h' : Fs.NamesH, snap.snapDirNamesX (snap.snapDirNames ++ backend.defragTmpList) J h' -∗
        ghostVar γh (1 : Qp).half (none : SnapPinSt) -∗ snapTouchOwn h' -∗
        snapDirOpen γl -∗ snapDirInvK sd γd γt γk γl γh img Rm))) $$ [Hi Hpin]
  · inext
    iunfold snapDirInvK at Hi
    icases Hi with ⟨⟨%J', %h', Harm⟩, Hb⟩
    icases Harm with (⟨Hd, Hpin'⟩ | ⟨-, #Ho, -⟩)
    rotate_left
    · ileft; iexact Ho
    ihave %he := ghostVar_agree _ _ _ _ _ $$ Hpin Hpin'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    iright
    icases snapDirOwnAt_names sd J h $$ Hd with ⟨Hn, Hback⟩
    iframe Hn Hpin Hpin'
    iintro %h'' Hn' Hpin Hto #Ho
    iunfold snapDirInvK
    iframe Hb
    iexists J, h''
    iright
    iframe Ho
    isplitl [Hback Hn']
    · iunfold snap.snapDirOwnAtC
      iapply Hback $$ Hn'
    iframe Hpin Hto
  icases later_or.1 $$ Hcut with (Ho | Hcut)
  · iunfold snapDirOpen at Ho
    imod Ho with Ho
    ihave %he := dghostVar_agree γl false (DFrac.own (1 : Qp).half) true DFrac.discard $$ Hl Ho
    cases he
  icases later_sep.1 $$ Hcut with ⟨Hnames, Hcut⟩
  imod Hnames with Hnames
  icases later_sep.1 $$ Hcut with ⟨Hpins, Hback⟩
  imod Hpins with ⟨Hpin, Hpin'⟩
  imod ghostVar_update_halves (none : SnapPinSt) γh _ _ $$ Hpin Hpin' with ⟨Hpin, Hpin'⟩
  iunfold snapDirPublish at Hpub
  imod Hpub $$ %_ %h %hT %hS Hl Hnames with ⟨#Ho, HC, %h', %htc, Hn'⟩
  imod Hclose $$ [Hback Hn' Hpin' Hto] with -
  · inext
    iapply Hback $$ %h' Hn' Hpin' [Hto] Ho
    iapply snapTouchOwn_congr h h' htc $$ Hto
  imodintro
  iframe HC
  iexists γh
  iunfold snapDirTrk
  iframe Hpin
  iunfold snapDirInvG
  iexists γt, γk, γl
  iframe Hinv Ho

/-- Two of the directory's invariants of one generation exclude each other: each holds the saved indices' authority. -/
theorem snapDirInvK_excl (sd sd' : GoString) (γd γt γk γl γh γt' γk' γl' γh' : GName)
    (img img' : w64 → backend.Data → IProp GF) (Rm Rm' : SnapRel GF) :
    snapDirInvK (GF := GF) sd γd γt γk γl γh img Rm ∗ snapDirInvK sd' γd γt' γk' γl' γh' img' Rm' ∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ⊢ False := by
  unfold snapDirInvK
  iintro ⟨⟨-, H1⟩, ⟨-, H2⟩, Hnc⟩
  icases H1 with (H1 | ⟨Hc, -⟩)
  rotate_left
  · iapply notCrashed_crashed $$ Hnc Hc
  icases H2 with (H2 | ⟨Hc, -⟩)
  rotate_left
  · iapply notCrashed_crashed $$ Hnc Hc
  iunfold snapDirBody at H1 H2
  icases H1 with ⟨%M1, %E1, %F1, %G1, %T1, Ha1, -⟩
  icases H2 with ⟨%M2, %E2, %F2, %G2, %T2, Ha2, -⟩
  ihave %hv := ghostMapAuth_valid_2 _ _ _ _ _ $$ Ha1 Ha2
  exfalso
  have h1 : ((1 : Qp) + 1).val ≤ 1 := hv.1
  simp at h1
  grind

/-- **The pin's name is the directory's** (2026-12-28): two handles of one directory (its ghost map `γd`), in one
generation, are at one pin name, whatever else they say. -/
theorem snapDirInvG_agree (sd sd' : GoString) (γd γh γh' : GName) (img img' : w64 → backend.Data → IProp GF)
    (Rm Rm' : SnapRel GF) (E : CoPset) (hE : (↑snapDirN : CoPset) ⊆ E) :
    ⊢ snapDirInvG (GF := GF) sd γd γh img Rm -∗ snapDirInvG sd' γd γh' img' Rm' -∗ |NC={E}=> ⌜γh = γh'⌝ := by
  iintro #H1 #H2 Hnc
  by_cases h : γh = γh'
  · imodintro; iframe Hnc; ipureintro; exact h
  iunfold snapDirInvG at H1 H2
  icases H1 with ⟨%γt, %γk, %γl, #Hi1, -⟩
  icases H2 with ⟨%γt', %γk', %γl', #Hi2, -⟩
  have h1 : (↑(snapDirNh γh) : CoPset) ⊆ E := CoPset.subseteq_trans (nclose_subseteq _ _) hE
  have h2 : (↑(snapDirNh γh') : CoPset) ⊆ E \ ↑(snapDirNh γh) := by
    intro p hp
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨hE p (nclose_subseteq _ _ p hp),
      fun hq => ndot_ne_disjoint snapDirN h p ⟨hq, hp⟩⟩
  imod inv_acc h1 $$ Hi1 with ⟨H1, -⟩
  imod inv_acc h2 $$ Hi2 with ⟨H2, -⟩
  ihave Hf : ▷ (False : IProp GF) $$ [H1 H2 Hnc]
  · inext
    iapply snapDirInvK_excl sd sd' γd γt γk γl γh γt' γk' γl' γh' img img' Rm Rm'
    iframe H1 H2 Hnc
  imod Hf with Hf
  iexfalso; iexact Hf

/-- **A share of the directory `γd`'s open snapshot directory** (2026-12-28; exclusive in its fraction `q`): the share
at the directory's pin, whichever handle it came with. What a holder keeps apart from the persistent handle
`snapDirInvH`; the shares outside the invariant add up to `1/2`. A call that writes the directory takes one, with the
handle, at the pin (`snapDirShr_open`), and gives it back. -/
def snapDirShr (γd : GName) (q : Qp) : IProp GF :=
  iprop(∃ (γh : GName) (sd : GoString) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF),
    snapDirInvG sd γd γh img Rm ∗ snapDirShare γh q)

theorem snapDirShr_intro (sd : GoString) (γd γh : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : SnapRel GF) (q : Qp) :
    snapDirInvG sd γd γh img Rm ∗ snapDirShare γh q ⊢ snapDirShr (GF := GF) γd q := by
  unfold snapDirShr
  iintro H; iexists γh, sd, img, Rm; iexact H

/-- A share in two halves. -/
theorem snapDirShr_half (γd : GName) (q : Qp) :
    snapDirShr (GF := GF) γd q ⊢ snapDirShr γd q.half ∗ snapDirShr γd q.half := by
  unfold snapDirShr
  iintro ⟨%γh, %sd, %img, %Rm, #Hi, H⟩
  icases (snapDirShare_half γh q).1 $$ H with ⟨H1, H2⟩
  isplitl [H1]
  · iexists γh, sd, img, Rm; iframe Hi H1
  · iexists γh, sd, img, Rm; iframe Hi H2

/-- **A share at a handle of the directory**: both at one pin name, what `SaveDBFrom` and `ReleaseSnapDBs` take. -/
theorem snapDirShr_open (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF)
    (q : Qp) (E : CoPset) (hE : (↑snapDirN : CoPset) ⊆ E) :
    ⊢ snapDirInvH (GF := GF) sd γd img Rm -∗ snapDirShr γd q -∗
      |NC={E}=> ∃ γh : GName, snapDirInvG sd γd γh img Rm ∗ snapDirShare γh q := by
  unfold snapDirInvH snapDirShr
  iintro ⟨%γh, #Hi⟩ ⟨%γh', %sd', %img', %Rm', #Hi', H⟩ Hnc
  imod snapDirInvG_agree sd sd' γd γh γh' img img' Rm Rm' E hE $$ Hi Hi' Hnc with ⟨Hnc, %he⟩
  subst he
  imodintro
  iframe Hnc
  iexists γh; iframe Hi H

/-- **Shares join**, wherever they were kept. -/
theorem snapDirShr_join (γd : GName) (q1 q2 : Qp) (E : CoPset) (hE : (↑snapDirN : CoPset) ⊆ E) :
    ⊢ snapDirShr (GF := GF) γd q1 -∗ snapDirShr γd q2 -∗ |NC={E}=> snapDirShr γd (q1 + q2) := by
  unfold snapDirShr
  iintro ⟨%γh, %sd, %img, %Rm, #Hi, H⟩ ⟨%γh', %sd', %img', %Rm', #Hi', H'⟩ Hnc
  imod snapDirInvG_agree sd sd' γd γh γh' img img' Rm Rm' E hE $$ Hi Hi' Hnc with ⟨Hnc, %he⟩
  subst he
  imodintro
  iframe Hnc
  iexists γh, sd, img, Rm
  iframe Hi
  iapply (snapDirShare_split γh q1 q2).2
  iframe H H'

/-- Two halves of a share, joined. -/
theorem snapDirShr_halves (γd : GName) (q : Qp) (E : CoPset) (hE : (↑snapDirN : CoPset) ⊆ E) :
    ⊢ snapDirShr (GF := GF) γd q.half -∗ snapDirShr γd q.half -∗ |NC={E}=> snapDirShr γd q := by
  have h := snapDirShr_join (GF := GF) γd q.half q.half E hE
  rw [Qp.half_add_half] at h
  exact h

/-- **A tracked share of the directory `γd`'s open snapshot directory** (`snapDirTrk`; exclusive): what a server that may
be restarted in its process keeps for its stop. -/
def snapDirTrkD (γd : GName) (q : Qp) : IProp GF :=
  iprop(∃ (γh : GName) (sd : GoString) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF),
    snapDirInvG sd γd γh img Rm ∗ snapDirTrk γh q)

/-- **Every share of the directory `γd`'s open snapshot directory** (exclusive; 2026-12-28), half of them tracked
(`snapDirTrk`), so that their holder may pin the directory again (`snapDirReopen_pin`, `SnapDirRepin.lean`): what a first
start's directory and a restart prefix's end come with, and what a graceful stop leaves for the next start in the
process. -/
def snapDirAll (γd : GName) : IProp GF :=
  iprop(∃ (γh : GName) (sd : GoString) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF),
    snapDirInvG sd γd γh img Rm ∗ snapDirTrk γh (1 : Qp).half.half ∗ snapDirShare γh (1 : Qp).half.half)

/-- The pin's whole outside half is every share. -/
theorem snapDirAll_intro (sd : GoString) (γd γh : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : SnapRel GF) :
    snapDirInvG sd γd γh img Rm ∗ snapDirTrk γh (1 : Qp).half ⊢ snapDirAll (GF := GF) γd := by
  unfold snapDirAll
  iintro ⟨#Hi, H⟩
  iexists γh, sd, img, Rm
  iunfold snapDirTrk at H
  icases (ghostVar_split_half γh (1 : Qp).half (none : SnapPinSt)).1 $$ H with ⟨H1, H2⟩
  iframe Hi
  isplitl [H1]
  · iunfold snapDirTrk; iexact H1
  iapply snapDirTrk_share
  iunfold snapDirTrk; iexact H2

/-- **What a running server's parts hold**: the tracked half for its stop, a quarter for the apply thread
(`ReleaseSnapDBs`), a quarter for the transport's snapshot receives (`SaveDBFrom`). -/
theorem snapDirAll_split (γd : GName) :
    snapDirAll (GF := GF) γd ⊢ snapDirTrkD γd (1 : Qp).half.half ∗
      snapDirShr γd (1 : Qp).half.half.half ∗ snapDirShr γd (1 : Qp).half.half.half := by
  unfold snapDirAll snapDirTrkD snapDirShr
  iintro ⟨%γh, %sd, %img, %Rm, #Hi, Ht, Hs⟩
  icases (snapDirShare_half γh (1 : Qp).half.half).1 $$ Hs with ⟨H1, H2⟩
  isplitl [Ht]
  · iexists γh, sd, img, Rm; iframe Hi Ht
  isplitl [H1]
  · iexists γh, sd, img, Rm; iframe Hi H1
  · iexists γh, sd, img, Rm; iframe Hi H2

/-- **The stopped server's parts, together again.** -/
theorem snapDirAll_join (γd : GName) (E : CoPset) (hE : (↑snapDirN : CoPset) ⊆ E) :
    ⊢ snapDirTrkD (GF := GF) γd (1 : Qp).half.half -∗ snapDirShr γd (1 : Qp).half.half.half -∗
      snapDirShr γd (1 : Qp).half.half.half -∗ |NC={E}=> snapDirAll γd := by
  iintro Ht H1 H2 Hnc
  imod snapDirShr_halves γd (1 : Qp).half.half E hE $$ H1 H2 Hnc with ⟨Hnc, Hs⟩
  iunfold snapDirTrkD at Ht
  iunfold snapDirShr at Hs
  icases Ht with ⟨%γh, %sd, %img, %Rm, #Hi, Ht⟩
  icases Hs with ⟨%γh', %sd', %img', %Rm', #Hi', Hs⟩
  imod snapDirInvG_agree sd sd' γd γh γh' img img' Rm Rm' E hE $$ Hi Hi' Hnc with ⟨Hnc, %he⟩
  subst he
  imodintro
  iframe Hnc
  iunfold snapDirAll
  iexists γh, sd, img, Rm
  iframe Hi Ht Hs

/-- **The directory `γd` stays open for this process's life** (`snapDirKept`; persistent). -/
def snapDirKeptD (γd : GName) : IProp GF :=
  iprop(∃ (γh : GName) (sd : GoString) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF),
    snapDirInvG sd γd γh img Rm ∗ snapDirKept γh)

instance snapDirKeptD_persistent (γd : GName) : Persistent (snapDirKeptD (GF := GF) γd) := by
  unfold snapDirKeptD; infer_instance

/-- It is a share of any fraction. -/
theorem snapDirKeptD_shr (γd : GName) (q : Qp) : snapDirKeptD (GF := GF) γd ⊢ snapDirShr γd q := by
  unfold snapDirKeptD snapDirShr
  iintro ⟨%γh, %sd, %img, %Rm, #Hi, #H⟩
  iexists γh, sd, img, Rm
  iframe Hi
  iapply snapDirKept_share $$ H

/-- **Every share given up**, for a server whose stop leaves nothing to restart from in its process. -/
theorem snapDirAll_kept (γd : GName) (E : CoPset) : snapDirAll (GF := GF) γd ⊢ |={E}=> snapDirKeptD γd := by
  unfold snapDirAll
  iintro ⟨%γh, %sd, %img, %Rm, #Hi, Ht, Hs⟩
  iunfold snapDirShare at Hs
  icases Hs with (Hs | #Hk)
  rotate_left
  · imodintro
    iunfold snapDirKeptD
    iexists γh, sd, img, Rm; iframe Hi Hk
  imod inv_alloc snapKeptN E (snapDirTrk (GF := GF) γh (1 : Qp).half) $$ [Ht Hs] with #Hk
  · inext
    iunfold snapDirTrk at Ht Hs
    iunfold snapDirTrk
    iapply (ghostVar_split_half γh (1 : Qp).half (none : SnapPinSt)).2
    iframe Ht Hs
  imodintro
  iunfold snapDirKeptD
  iexists γh, sd, img, Rm
  iframe Hi
  iunfold snapDirKept
  iexact Hk

/-- **The open handle of a server started after a crash** (persistent): the handle, and a share for whoever writes. -/
def snapDirInvL (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF) : IProp GF :=
  iprop(snapDirInvH sd γd img Rm ∗ snapDirKeptD γd)

instance snapDirInvL_persistent (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : SnapRel GF) : Persistent (snapDirInvL (GF := GF) sd γd img Rm) := by
  unfold snapDirInvL; infer_instance

theorem snapDirInvL_H (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF) :
    snapDirInvL (GF := GF) sd γd img Rm ⊢ snapDirInvH sd γd img Rm := by
  unfold snapDirInvL; iintro ⟨H, -⟩; iexact H

theorem snapDirInvL_kept (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF) :
    snapDirInvL (GF := GF) sd γd img Rm ⊢ snapDirKeptD γd := by
  unfold snapDirInvL; iintro ⟨-, H⟩; iexact H

theorem snapDirInvL_bare (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF) :
    snapDirInvL (GF := GF) sd γd img Rm ⊢ snapDirInvB sd γd img Rm := by
  iintro H; iapply snapDirInvH_bare; iapply snapDirInvL_H $$ H

theorem snapDirInvL_shr (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF)
    (q : Qp) : snapDirInvL (GF := GF) sd γd img Rm ⊢ snapDirShr γd q := by
  unfold snapDirInvL; iintro ⟨-, H⟩; iapply snapDirKeptD_shr $$ H

/-- `snapDirPre_openG` with every share: the prefix's end. -/
theorem snapDirPre_openA (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF)
    (C : IProp GF) (E : CoPset) (hE : ↑snapDirN ⊆ E) (hT : ↑snapTmpN ⊆ E \ ↑snapDirN)
    (hS : ↑Fs.osShN ⊆ E \ ↑snapDirN) :
    snapDirPre (GF := GF) sd γd img Rm C ⊢ |={E}=> snapDirInvH sd γd img Rm ∗ snapDirAll γd ∗ C := by
  iintro H
  imod snapDirPre_openG sd γd img Rm C E hE hT hS $$ H with ⟨⟨%γh, #Hi, Hs⟩, HC⟩
  imodintro
  iframe HC
  isplitr
  · iunfold snapDirInvH
    iexists γh; iexact Hi
  iapply snapDirAll_intro sd γd γh img Rm
  iframe Hi Hs

/-- The prefix's end for a server started after a crash (`snapDirInvL`). -/
theorem snapDirPre_open (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF)
    (C : IProp GF) (E : CoPset) (hE : ↑snapDirN ⊆ E) (hT : ↑snapTmpN ⊆ E \ ↑snapDirN)
    (hS : ↑Fs.osShN ⊆ E \ ↑snapDirN) :
    snapDirPre (GF := GF) sd γd img Rm C ⊢ |={E}=> snapDirInvL sd γd img Rm ∗ C := by
  iintro H
  imod snapDirPre_openA sd γd img Rm C E hE hT hS $$ H with ⟨#Hi, Ha, HC⟩
  imod snapDirAll_kept γd E $$ Ha with #Hk
  imodintro
  iframe HC
  iunfold snapDirInvL
  iframe Hi Hk

/-- **The open directory lent to a graceful restart's prefix** (exclusive; 2026-12-28): the handle, every share, and the
defragmentation's temporary names (`snap.defragTmpOwn`), which the prefix may remove; with the names back, `C`. -/
def snapDirReopen (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF)
    (C : IProp GF) : IProp GF :=
  iprop(snapDirInvH sd γd img Rm ∗ snapDirAll γd ∗ snap.defragTmpOwn sd ∗ (snap.defragTmpOwn sd -∗ C))

/-- **A snapshot at index `j` or above was opened** (persistent; D22 receiver epochs, S8d,
2026-10-24; the orchestrator's decision on W1, `notes/decisions.md`): a lower bound of the
monotone counter `γt` of the highest snapshot index `applySnapshot` has opened, whose authority the
apply thread keeps at most its applied index. The server's removal fact of its snapshot directory
(`snapDirBody`'s `Rm`): `OpenSnapshotBackend(i)` takes the file `i` after raising the counter to
`i`, and `storage.Release(i)` removes the files below `i`, whose `Rm j` follows from `Rm i`. -/
def snapTakenLb (γt : GName) (j : w64) : IProp GF := monoNatLbOwn γt (uint.nat j)

instance snapTakenLb_persistent (γt : GName) (j : w64) :
    Persistent (snapTakenLb (GF := GF) γt j) := by
  unfold snapTakenLb; infer_instance

/-- **What `Process` gets of a received message besides its bundle** (D22 S-i): for a `MsgSnap`,
its snapshot's index saved in the receiver's directory (`γd`). -/
def netSnapRecv (γd : GName) (st : MsgSt) : IProp GF :=
  iprop(⌜st.msg.Type' = MsgSnap⌝ → ∃ sn : SnapshotM, ⌜st.snap = some sn⌝ ∗
    snapSaved γd sn.Metadata'.Index')

instance netSnapRecv_persistent (γd : GName) (st : MsgSt) :
    Persistent (netSnapRecv (GF := GF) γd st) := by
  unfold netSnapRecv; infer_instance

/-- **A message received by member `id`** at `ml`: a fresh copy, owned with its entries' slots
and capacity, of a message `st` sent into the network to `id`, with its bundle; (D22 S-i) a
`MsgSnap`'s database saved in `id`'s snapshot directory `γd` (`netSnapRecv`). (2026-10-22, D38a)
Unmarshalled from the wire, the copy has no responses (the wire carries none: `MsgMarshals`).
(raft-entsize §4, 2026-11-10) The copy is owned at a content `c` (`msgPtsCC`) of the message's wire
fields with no responses and no unknown fields in its snapshot's conf state (until then
`msgPtsC ml 1 1 true st'` with `wireEq st st'` and no responses, the same by `msgPtsC_iff_CC`), of
bounded size when the payload says so (`N.Sz`), but for a `MsgSnap`: what `stepIn_intro` takes. -/
def netRecv (γn : NetNames GF) (id : w64) (γd : GName) (ml : Loc) : IProp GF :=
  iprop(∃ (st : MsgSt) (c : MsgC), msgPtsCC ml (DFrac.own 1) (DFrac.own 1) true c ∗
    ⌜c.model = ⟨st.msg, st.ents, st.snap, st.ctx, []⟩ ∧ c.csUfNil ∧ st.msg.To' = id ∧
      (γn.N.Sz → st.msg.Type' ≠ MsgSnap → msgSizeOk c)⌝ ∗
    (□ γn.N.P st) ∗ γn.N.O st ∗ netSnapRecv γd st)

/-- **The receiver's `Raft`** (`rafthttp.Raft`, persistent): `Process` of a received message with
a context the node API takes, given one of the receiver's resources `R` (back after the call),
returns raft's error (`nodeErr`: `nil`, `ErrStopped` or the context's; 2026-10-23, rafthttp stage 4:
the pipeline handler's error branch reads it, until then some error); `IsIDRemoved` (`false`: no
member is removed, the server's static membership; 2026-10-23, rafthttp stage 6, so the stream
handler never answers `410`), `ReportUnreachable`, `ReportSnapshot` from `True`, with no `R` (2026-10-23, rafthttp stage 6a: the
server's need none; only `Process` reads its logger under `lgMu`). (D22 S-i) `γd` names the receiver's snapshot directory (`netRecv`). -/
def netRaftOk (γn : NetNames GF) (id : w64) (γd : GName) (R : IProp GF) (r : GoInterface) :
    IProp GF :=
  iprop(∃ ri : GoInterfaceOk, ⌜r = GoInterface.ok ri⌝ ∗
    □ (∀ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (ml : Loc),
      {{ nodeCtx ctx cd ∗ R ∗ netRecv γn id γd ml }}
        (App (App (Val #(methods ri.ty go!"Process" ri.v)) (Val #(GoInterface.ok ctx))) (Val #ml))
      {{ (err : GoInterface), RET #err; nodeErr cd err ∗ R }}) ∗
    □ (∀ x : w64, {{ True }} (App (Val #(methods ri.ty go!"IsIDRemoved" ri.v)) (Val #x))
      {{ RET #false; True }}) ∗
    □ (∀ x : w64, {{ True }} (App (Val #(methods ri.ty go!"ReportUnreachable" ri.v)) (Val #x))
      {{ RET #(); True }}) ∗
    □ (∀ (x : w64) (s : w64), {{ True }}
      (App (App (Val #(methods ri.ty go!"ReportSnapshot" ri.v)) (Val #x)) (Val #s))
      {{ RET #(); True }}))

/-- **A started transport `tr` of the network `γn`** (persistent; the started transport's part of
`Transport.Start`'s axiom, D21 M2): `Send` takes the slice of messages, each with its bundle, which
the transport puts into the network (delivered to the slot holder of its `To`, possibly lost);
`Stop` returns; (D22 S-i) `SendSnapshot` takes a merged snapshot message (`snap.msgIs m ml rc`)
with its bundle (`netSnapBundle`), which the transport streams to the slot holder of its `To`
(possibly lost), closing the message (`CloseWithError`: its reader closed, one value on its
`closeC`) when done, or at once with `errMemberNotFound` if no peer is added for `To`.
(2026-10-24, rafthttp stage 6d, the user's choice) `Send` borrows `T`, its caller's resource: the
transport's read lock needs one of the mutex's reader tokens (the server's raft loop holds one).
(2026-10-24) Of the member `lid`: its messages are `lid`'s (`netBundle`). (2026-10-26, D43 M5c,
the user's (A)) `Stop` consumes `TS`, its caller's right to stop the transport: a transport whose
owner may still add peers is stopped only by that owner (Go's `AddPeer` panics on a stopped
transport); a frozen one's `TS` is `True`. -/
def netTransport (γn : NetNames GF) (lid : w64) (tr : GoInterface) (T TS : IProp GF)
    (TB : IProp GF := iprop(True)) : IProp GF :=
  iprop(∃ ti : GoInterfaceOk, ⌜tr = GoInterface.ok ti⌝ ∗
    □ (∀ (sl : GoSlice) (msL : List Loc),
      {{ sl ↦* msL ∗ ([∗list] m ∈ msL, netBundle γn.N lid m) ∗ T }}
        (App (Val #(methods ti.ty go!"Send" ti.v)) (Val #sl))
      {{ RET #(); T }}) ∗
    □ ({{ TS }} (App (Val #(methods ti.ty go!"Stop" ti.v)) (Val #())) {{ RET #(); TB }}) ∗
    □ (∀ (m ml : Loc) (rc : GoInterface),
      {{ snap.msgIs m ml rc ∗ netSnapBundle γn.N ml rc }}
        (App (Val #(methods ti.ty go!"SendSnapshot" ti.v)) (Val #m))
      {{ RET #(); True }}))

instance netTransport_persistent (γn : NetNames GF) (lid : w64) (tr : GoInterface)
    (T TS TB : IProp GF) : Persistent (netTransport γn lid tr T TS TB) := by
  unfold netTransport; infer_instance

/-- **The transport's concurrency bound** (D21 M2, the user's (A)): at most `2 ^ 29` calls
into a receiver's `Raft` at a time, each with one of the `netProcSlots` resources `R` the receiver
gives `Transport.Start`. True of Go physically (each call is a goroutine with its own stack), not
from rafthttp's structure. -/
def netProcSlots : Nat := 2 ^ 29

instance netRaftOk_persistent (γn : NetNames GF) (id : w64) (γd : GName) (R : IProp GF)
    (r : GoInterface) : Persistent (netRaftOk γn id γd R r) := by
  unfold netRaftOk; infer_instance

/-! ### The pool of `R`s (J8a-6, 2026-11-01; `notes/decisions.md`, "The transport's `R`s from a
thread pool") -/

/-- The namespace of the receiver's pool of `R`s. -/
def raftPoolN : Namespace := nroot .@ "rafthttp_raft_pool"

/-- **The receiver's pool of `R`s** (persistent): a thread pool (Perennial's `threadPool`) of the
resources its `Raft`'s `Process` borrows, from which a goroutine that calls `Process` borrows one
with its thread token for its life (`raftPool_borrow`) and gives it back when it exits
(`raftLoan_giveBack`), so no copy is ever lost; the transport's (`trFixed`), given to `Start`.
(revoke-open Q3 (i), 2026-11-06) At level 1 (`threadPool.isThreadPoolL`): a holder of a whole token
lends its level 1 (`raftPool_borrow`), a holder of level 1 alone borrows with it
(`raftPool_borrowL`: `GoAttach`'s stopped branch, the revocation's outer goroutine). -/
def raftPool (R : IProp GF) : IProp GF :=
  iprop(∃ γ : GName, threadPool.isThreadPoolL raftPoolN 1 γ R)

instance raftPool_persistent (R : IProp GF) : Persistent (raftPool R) := by
  unfold raftPool; infer_instance

/-- **An `R` lent out by the pool for a whole thread token** (exclusive): what a borrower gives back
with the `R`: the loan and (revoke-open, 2026-11-06) the token's levels not lent. -/
def raftLoan (R : IProp GF) : IProp GF :=
  iprop(∃ γ : GName, threadPool.isThreadPoolL raftPoolN 1 γ R ∗ threadPool.ownThreadLoan γ ∗
    levelTok 0 ∗ threadTokFrom 2)

/-- **An `R` lent out by the pool for a level-1 token** (exclusive; revoke-open, 2026-11-06). -/
def raftLoanL (R : IProp GF) : IProp GF :=
  iprop(∃ γ : GName, threadPool.isThreadPoolL raftPoolN 1 γ R ∗ threadPool.ownThreadLoan γ)

end defs

section pool
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- A pool from `n` copies of `R`, `threadBound GF ≤ n + 1` (`threadPool.initL`). -/
theorem raftPool_init (R : IProp GF) (E : CoPset) (n : Nat) (Hn : threadBound GF ≤ n + 1) :
    ([∗list] _x ∈ List.replicate n (), R) ⊢ |={E}=> raftPool R := by
  iintro HR
  imod threadPool.initL raftPoolN 1 R E n Hn $$ HR with ⟨%γ, #Hp⟩
  imodintro
  iunfold raftPool
  iexists γ
  iexact Hp

/-- **Borrow an `R`** with a thread token (and a later credit). -/
theorem raftPool_borrow (R : IProp GF) (E : CoPset) (HN : ↑raftPoolN ⊆ E) :
    £ 1 ∗ raftPool R ∗ threadTok ⊢ |={E}=> R ∗ raftLoan R := by
  iintro ⟨Hlc, #Hp, Htt⟩
  iunfold raftPool at Hp
  icases Hp with ⟨%γ, #Hp⟩
  icases (threadTok_level0 (GF := GF)).1 $$ Htt with ⟨H0, Ht1⟩
  icases (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).1 $$ Ht1 with ⟨H1, H2⟩
  imod threadPool.borrowL_lc raftPoolN 1 γ R E HN $$ [Hlc Hp H1] with ⟨HR, Hl⟩
  · iframe; iframe #
  imodintro
  iframe HR
  iunfold raftLoan
  iexists γ
  iframe; iframe #

/-- **Give a borrowed `R` back**, for the thread token. -/
theorem raftLoan_giveBack (R : IProp GF) (E : CoPset) (HN : ↑raftPoolN ⊆ E) :
    raftLoan R ∗ R ⊢ |={E}=> threadTok := by
  iintro ⟨Hl, HR⟩
  iunfold raftLoan at Hl
  icases Hl with ⟨%γ, #Hp, Hl, H0, H2⟩
  imod threadPool.giveBackL raftPoolN 1 γ R E HN $$ [Hp Hl HR] with H1
  · iframe; iframe #
  imodintro
  iapply (threadTok_level0 (GF := GF)).2
  iframe H0
  iapply (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).2
  iframe

/-- **Borrow an `R`** with a level-1 token (and a later credit; revoke-open, 2026-11-06). -/
theorem raftPool_borrowL (R : IProp GF) (E : CoPset) (HN : ↑raftPoolN ⊆ E) :
    £ 1 ∗ raftPool R ∗ levelTok 1 ⊢ |={E}=> R ∗ raftLoanL R := by
  iintro ⟨Hlc, #Hp, H1⟩
  iunfold raftPool at Hp
  icases Hp with ⟨%γ, #Hp⟩
  imod threadPool.borrowL_lc raftPoolN 1 γ R E HN $$ [Hlc Hp H1] with ⟨HR, Hl⟩
  · iframe; iframe #
  imodintro
  iframe HR
  iunfold raftLoanL
  iexists γ
  iframe; iframe #

/-- **Give an `R` borrowed with a level-1 token back**, for the token (revoke-open, 2026-11-06). -/
theorem raftLoanL_giveBack (R : IProp GF) (E : CoPset) (HN : ↑raftPoolN ⊆ E) :
    raftLoanL R ∗ R ⊢ |={E}=> levelTok 1 := by
  iintro ⟨Hl, HR⟩
  iunfold raftLoanL at Hl
  icases Hl with ⟨%γ, #Hp, Hl⟩
  iapply threadPool.giveBackL raftPoolN 1 γ R E HN $$ [Hp Hl HR]
  iframe; iframe #

end pool


/-! ### A frozen message's content form is its read-only content (raft-entsize §4) -/

section contentRo
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

theorem bytesCC_bytesC (ds : GoSlice) (o : Option (List w8)) :
    bytesCC (GF := GF) ds DFrac.discard o ⊢ bytesC ds o := by
  rcases o with _ | bs
  · simp only [bytesCC, bytesC]; iintro %H; ipureintro; exact H
  · simp only [bytesCC, bytesC]; iintro ⟨%H, #Hs⟩; iframe Hs; ipureintro; exact H

theorem csPtsCC_csRoC (p : Loc) (c : CSC) (al : Bool) :
    csPtsCC (GF := GF) p DFrac.discard c al ⊢ csRoC p c := by
  unfold csPtsCC csRoC
  iintro ⟨%sv, %sl, %so, %sn, %pa, %Hnn, #HV, #Hv, #HL, #Hl, #HO, #Ho, #HN, #Hn, #HA, #cA, -, #Hpb⟩
  iexists sv, sl, so, sn, pa
  iframe HV Hv HL Hl HO Ho HN Hn HA cA Hpb
  ipureintro; exact Hnn

theorem csOptCC_csOptC (p : Loc) (o : Option CSC) :
    csOptCC (GF := GF) p DFrac.discard o ⊢ csOptC p o := by
  rcases o with _ | c
  · simp only [csOptCC, csOptC]; iintro %H; ipureintro; exact H
  · simp only [csOptCC, csOptC]
    iintro (H | H)
    · iapply csPtsCC_csRoC $$ H
    · iapply csPtsCC_csRoC $$ H

theorem smPtsCC_metaRoC (p : Loc) (m : SnapMetaC) :
    smPtsCC (GF := GF) p DFrac.discard m ⊢ metaRoC p m := by
  unfold smPtsCC metaRoC
  iintro ⟨%pc, %pi, %pt, %Hnn, #HC, Hc, #HI, #cI, #HT, #cT, #Hpb⟩
  ihave #Hc := csOptCC_csOptC _ _ $$ Hc
  iexists pc, pi, pt
  iframe HC Hc HI cI HT cT Hpb
  ipureintro; exact Hnn

theorem smOptCC_metaOptC (p : Loc) (o : Option SnapMetaC) :
    smOptCC (GF := GF) p DFrac.discard o ⊢ metaOptC p o := by
  rcases o with _ | m
  · simp only [smOptCC, metaOptC]; iintro %H; ipureintro; exact H
  · simp only [smOptCC, metaOptC]; iapply smPtsCC_metaRoC

theorem ownSnapCC_snapRoC (p : Loc) (s : SnapC) :
    ownSnapCC (GF := GF) p DFrac.discard s ⊢ snapRoC p s := by
  unfold ownSnapCC snapRoC
  iintro ⟨%ds, %pm, %Hnn, #HD, Hd, #HM, Hm, #Hpb⟩
  ihave #Hd := bytesCC_bytesC _ _ $$ Hd
  ihave #Hm := smOptCC_metaOptC _ _ $$ Hm
  iexists ds, pm
  iframe HD Hd HM Hm Hpb
  ipureintro; exact Hnn

theorem snapOptCC_snapOptC (p : Loc) (o : Option SnapC) :
    snapOptCC (GF := GF) p DFrac.discard o ⊢ snapOptC p o := by
  rcases o with _ | s
  · simp only [snapOptCC, snapOptC]; iintro %H; ipureintro; exact H
  · simp only [snapOptCC, snapOptC]; iapply ownSnapCC_snapRoC

/-- **A read-only message at its content, without responses, is frozen at that content**
(`msgRoC`): what a handed-out message (`msgOut`) gives the network's bundle. -/
theorem msgPtsCC_msgRoC (l : Loc) (c : MsgC) (hr : c.resps = []) :
    msgPtsCC (GF := GF) l DFrac.discard DFrac.discard false c ⊢ msgRoC l c := by
  cases c with
  | mk f rs =>
  simp only [MsgC.resps] at hr
  subst hr
  unfold msgPtsCC
  iintro ⟨%pty, %pto, %pfr, %pte, %plt, %pix, %pco, %pvo, %prj, %prh, %es, %els, %ps, %cs,
    %rsl, %Hnn, #HTy, #cTy, #HTo, #cTo, #HFr, #cFr, #HTe, #cTe, #HLt, #cLt, #HIx, #cIx, #HCo, #cCo,
    #HVo, #cVo, #HRj, #cRj, #HRh, #cRh, #HEs, #Hes, #Hents, -, #HSn, Hsn, #HCx, #Hcx, #HRs, #Hrs,
    #Hpb⟩
  ihave #Hsn := snapOptCC_snapOptC _ _ $$ Hsn
  simp only [msgRoC, respsRoC, MsgC.f, MsgC.resps, List.map_nil] at *
  isplitl
  · unfold msgFRoC
    iexists pty, pto, pfr, pte, plt, pix, pco, pvo, prj, prh, es, els, ps, cs, rsl
    iframe HTy cTy HTo cTo HFr cFr HTe cTe HLt cLt HIx cIx HCo cCo HVo cVo HRj cRj HRh cRh
    iframe HEs Hes Hents HSn Hsn HCx Hcx HRs Hrs Hpb
    ipureintro; exact Hnn
  iempintro

end contentRo


section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

end lemmas

section lemmasG1
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **A network's names, allocated** for the members `S` (the closed theorem's, once per
cluster): its payload and directory chosen, a slot per member, the streams' registry (empty;
stage 6a). -/
theorem netNames_alloc (N : NetPayload GF) (dir : w64 → List GoString) (S : GMap w64 Unit)
    (E : CoPset) :
    ⊢ |={E}=> ∃ γn : NetNames GF, ⌜γn.N = N ∧ γn.dir = dir⌝ ∗
      ([∗map] id ↦ _u ∈ S, netSlot γn id) ∗
      inv streamRegN iprop(∃ m : GMap GName StreamKey, ghostMapAuth γn.reg 1 m) := by
  imod ghost_map_alloc (GF := GF) S with ⟨%g, -, Hs⟩
  imod ghost_map_alloc_empty (GF := GF) (K := GName) (V := StreamKey) with ⟨%gr, Hr⟩
  imod (inv_alloc streamRegN E iprop(∃ m : GMap GName StreamKey, ghostMapAuth gr 1 m)) $$ [Hr]
    with #Hi
  · iexists _; iexact Hr
  imodintro
  iexists ⟨N, g, dir, gr, fun _ _ => iprop(True)⟩
  iframe Hi
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  unfold netSlot
  iexact Hs

end lemmasG1

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]


/-- **A member's snapshot directory, at names allocated before** (2026-10-26, D22 J2, R-loc: the
names are raft's `RaftNames.reSnapLoc`, fixed before the member starts): from the directory's right
(`snap.snapDirOwn` at the data directory `dd`'s paths, `bootOk`'s; restart S6a, M1),
(S5) the claims on every index's snapshot name, free (`snapFreeAll`, `bootOk`'s), and the directory
map's authority, empty, the directory's invariant (a fresh data directory: no `.snap.db` file), which
keeps the right (claim #34, 2026-11-23: the claim on the directory's other names; until then the right
named the map). (F1 option 2, 2026-12-04, #50 7422122844) In the open state (the carve happens before the
invariant, so a first start has no prefix to pin): the keep and the open handle. (row 6b-2, 2026-12-19) From the claim
without the defragmentation's temporary names (`snap.snapDirOwnAtC`, the open arm's), which the caller carved
(`snapCrash.snapDirOwnAt_carve`), keeping `snap.defragTmpOwn` for its defragmentation cell. -/
theorem snapDir_initG (sd : GoString)
    (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF) (E : CoPset) :
    ⊢ (∃ (J : Fs.Ino) (h : Fs.NamesH), snap.snapDirOwnAtC (snap.snapDBPath sd) J h ∗ snapTouchOwn h) -∗
      snapFreeAll (snap.snapDBPath sd) -∗
      ghostMapAuth γd 1 (∅ : GMap w64 Unit) ={E}=∗
      snapDirKeep sd γd img Rm ∗ ∃ γh : GName, snapDirInvG sd γd γh img Rm ∗ snapDirTrk γh (1 : Qp).half := by
  iintro Ho Hfree Ha
  icases Ho with ⟨%J, %h, Ho, Hto⟩
  imod token_alloc (GF := GF) with ⟨%γk, Ht⟩
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := TakeSt) with ⟨%γt, HT⟩
  imod dghostVar_alloc (GF := GF) true with ⟨%γl, Hl⟩
  imod dghostVar_persist γl 1 true $$ Hl with #Hop
  imod ghostVar_alloc (GF := GF) (none : SnapPinSt) with ⟨%γh, Hp⟩
  icases (ghostVar_split_half γh 1 _).1 $$ Hp with ⟨Hp, Hs⟩
  imod (inv_alloc (snapDirNh γh) E (snapDirInvK sd γd γt γk γl γh img Rm)) $$ [Ho Hto Hp Ha HT Hfree] with #Hi
  · iunfold snapDirInvK
    isplitl [Ho Hto Hp]
    · iexists J, h
      iright
      iframe Ho
      isplitr
      · iunfold snapDirOpen
        iexact Hop
      iframe Hp Hto
    ileft
    iunfold snapDirBody
    iunfold snapFreeAll at Hfree
    icases Hfree with ⟨%F, %hF, HF⟩
    iexists (∅ : GMap w64 backend.Data), (∅ : GMap w64 Unit), F, (∅ : GMap w64 Unit), (∅ : GMap w64 TakeSt)
    iframe Ha HT HF
    isplitr
    · ipureintro; intro i; simp only [GMap.lookup_empty]; exact ⟨fun _ => by simp, fun _ => hF i⟩
    isplitr
    · ipureintro; intro i; simp only [GMap.lookup_empty]; simp
    isplitr
    · ipureintro; intro i h; exact absurd (GMap.lookup_empty i) h
    isplitr
    · iapply BigSepM.bigSepM_empty.2; itrivial
    isplitr
    · iapply BigSepM.bigSepM_empty.2; itrivial
    isplitr
    · iapply BigSepM.bigSepM_empty.2; itrivial
    · imodintro; iintro %i %h; exact absurd (GMap.lookup_empty i) h
  imodintro
  iunfold snapDirKeep
  isplitl [Ht]
  · iexists γt, γk, γl, γh
    iframe Hi Ht
  iexists γh
  isplitr
  · iunfold snapDirInvG
    iexists γt, γk, γl
    iframe Hi
    iunfold snapDirOpen
    iexact Hop
  iunfold snapDirTrk
  iexact Hs

/-- `snapDir_initG` with every share (`snapDirAll`). -/
theorem snapDir_init (sd : GoString)
    (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF) (E : CoPset) :
    ⊢ (∃ (J : Fs.Ino) (h : Fs.NamesH), snap.snapDirOwnAtC (snap.snapDBPath sd) J h ∗ snapTouchOwn h) -∗
      snapFreeAll (snap.snapDBPath sd) -∗
      ghostMapAuth γd 1 (∅ : GMap w64 Unit) ={E}=∗
      snapDirKeep sd γd img Rm ∗ snapDirInvH sd γd img Rm ∗ snapDirAll γd := by
  iintro Ho Hfree Ha
  imod snapDir_initG sd γd img Rm E $$ Ho Hfree Ha with ⟨Hk, %γh, #Hi, Hs⟩
  imodintro
  iframe Hk
  isplitr
  · iunfold snapDirInvH
    iexists γh; iexact Hi
  iapply snapDirAll_intro sd γd γh img Rm
  iframe Hi Hs

/-- **What the taker of the file `i` lends its rename**: at the file's inode, the ticket of the slot, held, with the
invariant the slot is in. -/
def takeLend (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF) (i : w64)
    (D : backend.Data) (J : Fs.Ino) (is : Fs.Ino) : IProp GF :=
  iprop(∃ (γt γk γl γh : GName) (h : Fs.NamesH), inv (snapDirNh γh) (snapDirInvK sd γd γt γk γl γh img Rm) ∗
    snapTicket γt i ((J, h, is, D), none))

/-- **A file taken from the snapshot directory** (exclusive): half of its name's claim, in the directory `J`, and the
ticket (`takeLend`), sealed as `OpenSnapshotBackend` takes it. The other half and the file stay in the directory's slot. -/
def snapTaken (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF) (i : w64)
    (D : backend.Data) (J : Fs.Ino) : IProp GF :=
  storage.snapHeldQ (snap.snapDBPath sd i) (1 : Qp).half J (takeLend sd γd img Rm i D J) iprop(True)

/-- **The take** (2026-12-28; until then it handed out the whole claim with the file and made `□ Rm i` at once, before
Go's directory stopped listing the file: `notes/axiom-review/releasesnapdbs-held.md`). A saved index `i` whose removal
fact the taker's `R` refutes is in the directory or already taken; the taker's update turns `R` into the hold `Rm.hold i`
(and a `Q` it keeps), given the image's certificate at the data `D` it finds. The hold goes into the slot; it rules out a
second take, whose slot has one too (`SnapRel.hold_excl`). The taker gets the ticket and half of the name's claim
(`snapTaken`), and the certificate.

Any mask holding the directory's namespace (the robust store takes inside its own invariant); a crash-token update, the
invariant having a crashed side; a later credit strips the invariant's later. Over the bare handle: the take steps no
claim, so it holds before a restart's prefix has ended too. -/
theorem snapDir_takeQ_mask (E : CoPset) (hE : (↑snapDirN : CoPset) ⊆ E) (sd : GoString) (γd : GName)
    (img : w64 → backend.Data → IProp GF) (Rm : SnapRel GF) (i : w64) (R : IProp GF) (Q : backend.Data → IProp GF) :
    ⊢ £ 1 -∗ snapDirInvB sd γd img Rm -∗ snapSaved γd i -∗ R -∗
      (R -∗ Rm i -∗ False) -∗ (∀ D : backend.Data, R -∗ □ img i D ==∗ Rm.hold i ∗ Q D) -∗
      |NC={E}=> ∃ (D : backend.Data) (J : Fs.Ino), Q D ∗ snapTaken sd γd img Rm i D J ∗ □ img i D := by
  iintro Hlc #Hh #Hsv HR Hno Hup Hnc
  iunfold snapDirInvB at Hh
  icases Hh with ⟨%γt, %γk, %γl, %γh, #Hinv⟩
  imod snapDirInv_acc γh hE $$ Hinv with ⟨Hi, Hclose⟩
  imod (lc_fupd_elim_later (P := snapDirInvK sd γd γt γk γl γh img Rm)) $$ Hlc Hi with Hi
  iunfold snapDirInvK at Hi
  icases Hi with ⟨Hdi, Hb⟩
  icases Hb with (Hb | ⟨Hc, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hc
  iunfold snapDirBody at Hb
  icases Hb with ⟨%M, %Es, %F, %Gn, %T, Ha, HT, %HF, %HTG, %HTn, HM, HFr, HTs, HGs, #HEs⟩
  iunfold snapSaved at Hsv
  ihave %HEi := ghost_map_lookup $$ Ha Hsv
  have hEi : Es.lookup i ≠ none := by simp [HEi]
  cases hMi : M.lookup i with
  | none =>
    iexfalso
    rcases (HTG i).2 ⟨hEi, hMi⟩ with ht | hg
    · -- already taken: two holds
      obtain ⟨st, hst⟩ := Option.ne_none_iff_exists'.1 ht
      icases (BigSepM.bigSepM_delete (Φ := fun (j : w64) (st : TakeSt) => takenSlot sd img Rm j st) hst).1 $$ HTs
        with ⟨Hs, -⟩
      ihave #Himg := takenSlot_img sd img Rm i st $$ Hs
      imod Hup $$ %_ HR Himg with ⟨Hhold, -⟩
      iapply takenSlot_excl sd img Rm i st i
      iframe Hs Hhold
    · -- gone: the removal fact
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hg
      icases (BigSepM.bigSepM_delete (Φ := fun (j : w64) (_u : Unit) => takenGone sd Rm j) hu).1 $$ HGs with ⟨Hg, -⟩
      iunfold takenGone at Hg
      icases Hg with ⟨-, #Hr⟩
      iapply Hno $$ HR Hr
  | some D =>
    icases (BigSepM.bigSepM_delete (Φ := fun (j : w64) (D : backend.Data) => iprop(snapFileAt sd Es j D ∗
      □ img j D)) hMi).1 $$ HM with ⟨⟨Hf, #Himg⟩, HM⟩
    imod Hup $$ %D HR Himg with ⟨Hhold, HQ⟩
    iunfold snapFileAt at Hf
    icases Hf with (⟨-, Hf⟩ | ⟨%hn, -⟩)
    rotate_left
    · exact absurd hn hEi
    imod fileAtDurS_halves sd i D $$ Hf with ⟨%J, %h, %is, Hd, Hq⟩
    -- neither taken nor gone before
    have hTi : T.lookup i = none := Classical.byContradiction fun hc => by
      have := ((HTG i).1 (.inl hc)).2; rw [hMi] at this; cases this
    have hGi : Gn.lookup i = none := Classical.byContradiction fun hc => by
      have := ((HTG i).1 (.inr hc)).2; rw [hMi] at this; cases this
    imod ghost_map_insert i (((J, h, is, D), none) : TakeSt) hTi $$ HT with ⟨HT, Hti⟩
    ihave HTs := (BigSepM.bigSepM_insert (Φ := fun (j : w64) (st : TakeSt) => takenSlot sd img Rm j st)
      (m := T) (i := i) (x := (((J, h, is, D), none) : TakeSt)) hTi).2 $$ [HTs Hd Hhold]
    · iframe HTs
      iapply (show takenHeld sd img Rm i J h is D ⊢ takenSlot sd img Rm i ((J, h, is, D), none) from .rfl)
      iunfold takenHeld
      iframe Hd Himg Hhold
    imod Hclose $$ [Hdi Ha HT HM HFr HTs HGs] with -
    · inext
      iunfold snapDirInvK
      iframe Hdi
      ileft
      iunfold snapDirBody
      iexists GMap.delete i M, Es, F, Gn, T.insert i ((J, h, is, D), none)
      iframe Ha HT HM HFr HTs HGs HEs
      isplitr
      · ipureintro
        intro j
        by_cases hji : i = j
        · subst hji
          rw [GMap.lookup_delete M i]
          constructor
          · intro h; exact absurd ((HF i).1 h).1 hEi
          · intro h; exact absurd h.1 hEi
        · rw [GMap.lookup_delete_ne M hji]; exact HF j
      isplitr
      · ipureintro
        intro j
        by_cases hji : i = j
        · subst hji
          have e1 : (T.insert i (((J, h, is, D), none) : TakeSt)).lookup i = some ((J, h, is, D), none) :=
            GMap.lookup_insert _ _ _
          rw [GMap.lookup_delete M i, e1]
          exact ⟨fun _ => ⟨hEi, rfl⟩, fun _ => .inl (by simp)⟩
        · have e1 : (T.insert i (((J, h, is, D), none) : TakeSt)).lookup j = T.lookup j :=
            GMap.lookup_insert_ne _ _ hji
          rw [GMap.lookup_delete_ne M hji, e1]; exact HTG j
      · ipureintro
        intro j hj
        by_cases hji : i = j
        · subst hji; exact hGi
        · have e1 : (T.insert i (((J, h, is, D), none) : TakeSt)).lookup j = T.lookup j :=
            GMap.lookup_insert_ne _ _ hji
          rw [e1] at hj; exact HTn j hj
    imodintro
    iframe Hnc
    iexists D, J
    iframe HQ Himg
    iunfold snapTaken
    iapply storage.snapHeldQ_intro
    isplitl
    · rcases hfs : backend.theFs GF with _ | ⟨S, ok, has, ne⟩
      · simp only [backend.onFs_none hfs]
        iexact Hq
      · letI := S; letI := ok; letI := has
        simp only [backend.onFs_some hfs]
        icases Hq with ⟨Hq, Hnd⟩
        iexists snap.snapDBName i, h, is
        iframe Hq Hnd
        iunfold takeLend
        iexists γt, γk, γl, γh, h
        iframe Hinv
        iunfold snapTicket
        iexact Hti
    · itrivial

/-- `snapDir_takeQ_mask` at the whole mask, keeping nothing. -/
theorem snapDir_take (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : SnapRel GF) (i : w64) (R : IProp GF) :
    ⊢ £ 1 -∗ snapDirInvB sd γd img Rm -∗ snapSaved γd i -∗ R -∗
      (R -∗ Rm i -∗ False) -∗ (R ==∗ Rm.hold i) -∗
      |NC={⊤}=> ∃ (D : backend.Data) (J : Fs.Ino), snapTaken sd γd img Rm i D J ∗ □ img i D := by
  iintro Hlc #Hh #Hsv HR Hno Hup Hnc
  imod (snapDir_takeQ_mask ⊤ CoPset.subseteq_top sd γd img Rm i R (fun _ => iprop(True)))
    $$ Hlc Hh Hsv HR Hno [Hup] Hnc with ⟨Hnc, %D, %J, -, Ht⟩
  · iintro %D HR -
    imod Hup $$ HR with Hh
    imodintro
    iframe Hh
  imodintro
  iframe Hnc
  iexists D, J
  iexact Ht

-- (2026-10-27) `snapLocal_of_saved` (`snapSaved` as raft's `snapLocal`, by `RaftNames.reSnapLoc`)
-- deleted with the server's port onto raft's node API: the server's clusters send no snapshot.

-- (restart S6a, M1, 2026-11-13: the axiom review's M1, approved by the user via etcd-grove-81)
-- `snapDir_alloc` (an invariant for any `ss` from a fresh ghost map, no right to the directory)
-- deleted, unused: a second invariant over one directory made `SaveDBFrom`'s kept-file branch give
-- `snapSaved` of an index the second invariant did not know. The directory's right
-- (`snap.snapDirOwn`, `bootOk`) is consumed by `snapDir_init`, and the invariant holds it (claim #34,
-- 2026-11-23: the file extension's claim on the directory's other names; until then the record
-- `snap.snapDirIs` it made).

end lemmas

/-! ### The transport's slot in the boot hub

(2026-11-03, the final whole-`bootOk` review's M2; the slot convention the user approved,
`notes/spec-first-plan.md`, "The slot convention".) `NewServer.spec` names what it asks of a
member's URL directory only through `rafthttp.bootCfg`, sealed (`etc/import-all.txt`). It is a
coupling with raft's peers, which the transport owns (the convention's first form): the transport
adds every other peer of raft's configuration to itself, so its handler finds the sender of any
request only if the directory names exactly raft's peers, and it serves at most `peersMax` of them;
raft's peers are the slot's parameter. Not a condition on the configuration (the directory is the
network's name, `NetNames.dir`), so it takes none. -/

/-- **A one-member directory** (rafthttp stage 6d; the one-member examples'): the member `id`'s one
peer URL `url`, no other member. -/
def dirOne (id : w64) (url : GoString) (i : w64) : List GoString := if i = id then [url] else []

/-- **The transport's condition on its URL directory `dir`, of raft's peers `ps`** (sealed): the
members `dir` names are exactly `ps`, at most `peersMax` of them. -/
@[no_expose] def rafthttp.bootCfg (dir : w64 → List GoString) (ps : List w64) : Prop :=
  (∀ f, dir f ≠ [] ↔ f ∈ ps) ∧ ps.length ≤ peersMax

/-- `rafthttp.bootCfg` of a one-member directory (`dirOne`) and its member. -/
theorem rafthttp.bootCfg_dirOne (id : w64) (url : GoString) :
    rafthttp.bootCfg (dirOne id url) [id] := by
  unfold rafthttp.bootCfg
  refine ⟨fun f => ?_, by unfold peersMax; simp⟩
  unfold dirOne
  by_cases h : f = id <;> simp [h]

/-- `rafthttp.bootCfg` from the directory's members (`hdir`), at most three (the examples'
clusters). -/
theorem rafthttp.bootCfg_of (dir : w64 → List GoString) (ps : List w64)
    (hdir : ∀ f, dir f ≠ [] ↔ f ∈ ps) (hlen : ps.length ≤ 3) : rafthttp.bootCfg dir ps :=
  ⟨hdir, by unfold peersMax; omega⟩

/-- `rafthttp.bootCfg` from the directory's members (`hdir`), at most `peersMax` of them (the
clusters of any size, `examples/etcd/putgetN`; the clusterN Scope, 2026-11-15). -/
theorem rafthttp.bootCfg_of_le (dir : w64 → List GoString) (ps : List w64)
    (hdir : ∀ f, dir f ≠ [] ↔ f ∈ ps) (hlen : ps.length ≤ peersMax) : rafthttp.bootCfg dir ps :=
  ⟨hdir, hlen⟩

/-- **What the server's proof takes from `rafthttp.bootCfg`**: the directory's members are raft's
peers (the transport's `AddPeer`s and its handler's sender lookup). -/
theorem rafthttp.bootCfg_mem {dir : w64 → List GoString} {ps : List w64}
    (h : rafthttp.bootCfg dir ps) (f : w64) : dir f ≠ [] ↔ f ∈ ps := h.1 f

/-- **What the server's proof takes from `rafthttp.bootCfg`**: at most `peersMax` peers (the
transport's reader slots; raft's peer count within `int`). -/
theorem rafthttp.bootCfg_len {dir : w64 → List GoString} {ps : List w64}
    (h : rafthttp.bootCfg dir ps) : ps.length ≤ peersMax := h.2

end EtcdGrove
end Perennial
