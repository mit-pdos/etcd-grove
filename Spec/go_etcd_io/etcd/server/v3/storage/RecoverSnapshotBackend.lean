/-
`storage.RecoverSnapshotBackend(cfg, oldbe, snapshot, beExist, hooks)` (`server/storage/backend.go`),
for `recoverSnapshot`'s restart path (bootstrap restart S4-A, claim #34): translated with its body and
proved (`Proof/go_etcd_io/etcd/server/v3/storage/RecoverSnapshotBackend.lean`, 2026-12-02; proposed
earlier the same day, before the translation). Changed when proved: the recovery wand also returns a
frame `Kr` (`RT -∗ rsbRecPre … ∗ Kr`), given back in the recovery post, so a caller whose `RT` carries
more than the recovery spends gets the rest back.

The Go (etcd fork, `backend.go`):

    consistentIndex := uint64(0)
    if beExist { consistentIndex, _ = schema.ReadConsistentIndex(oldbe.ReadTx()) }
    if snapshot.Metadata.GetIndex() <= consistentIndex { lg.Info(...); return oldbe, nil }
    lg.Info(...)
    oldbe.Close()
    return OpenSnapshotBackend(cfg, snap.New(cfg.Logger, cfg.SnapDir()), snapshot, hooks)

Why the triple is provable over its callees' proved specs once translated: the read is
`schema.ReadConsistentIndex.spec` at the backend's meta view (`isMetaBackend`'s `ReadTx` gives the
`metaReadTx` it takes; the view's persistent read gives `readCIAU`'s two reads at the index `c`); the
skip returns `oldbe`; the recovery branch spends what the caller's wand gives on `backend.Close.spec`
(its error ignored, as Go ignores it) and `OpenSnapshotBackend.spec` at the snapshotter `snap.New.spec`
makes (fresh, so its `dirReadOk` is the post's existential); `GetIndex` and the log lines as everywhere.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.InvOpen
public import Perennial.ProgramLogic.Bounds
public import Proof.go_etcd_io.raft.v3.InvPb
public import Proof.go_etcd_io.raft.v3.PbContentOwn
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Image
public import Proof.go_etcd_io.etcd.server.v3.storage.SnapHeld
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RenStepGive
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvStop
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCindex

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI backend storage go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

/-- **The backend `bo` as an interface value** (`backend.Backend`). -/
abbrev rsbBe (bo : Loc) : GoInterface :=
  interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #bo

/-- **What the recovery branch spends** (`oldbe.Close()`, then `OpenSnapshotBackend`): the old
backend's `Close` premises (`backend.Close.spec`'s, at its names `γo`, its whole open token, a stop
request `X ⇒ Y`), the snapshot's database file held (`snapHeld`, the taker's `R'`), the claim on the
backend path's name (`bPath γd`, the old backend's file) and `openPre` for the new backend over the
file's data `D`, with the hooks `hk`. -/
def rsbRecPre (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bo hk : Loc) (md : SnapshotMetadataM)
    (γo : BNames) (P0 : BParams) (W0 Pk0 X Y : IProp GF) (t : Option Fs.Ino)
    (P : BParams) (D : Data) (W Pk K : BNames → IProp GF) (γd : VDB) (R' : IProp GF) : IProp GF :=
  -- (D11 (b) layer 2, ledger 2026-12-11 "the backend's commit chain") the old backend at the stop request's held
  -- resources `Pkh0 Sv0` (`backend.Close.spec`'s)
  iprop(∃ (Pkh0 Sv0 : IProp GF) (Hk0 : Data → IProp GF), isBackendS γo P0 W0 Pk0 Pkh0 Sv0 bo (fun _ => iprop(True)) Hk0 ∗
    isStopChansM γo P0 W0 Pk0 bo t ∗ bOpen γo 1 ∗ X ∗
    commitReq γo P0 Pk0 Pkh0 Sv0 bo X Y (fun _ => iprop(True)) Hk0 ∗
    snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') D R' ∗
    bPath γd (config.backendPathOf cfg.DataDir') ∗
    openPre cfg (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk)
      P D W Pk K .plain)

/-- (B4-R R4 point 3, Q3, 2026-12-05, decided by etcd-grove-03, ledger) **What the recovery branch spends, in any
mode**: `rsbRecPre`'s, with the new backend's open in the mode `bm`, the caller's update at the rename's commit
(`renStep`) and the open's file input after it (`OpenSnapshotBackend.spec`'s, generalized in place). `rsbRecPre` is
the plain caller's (`rsbRecPre_M`). ((F), 2026-12-05) The backend path's claim at code's fraction `c2`, the update
adding the caller's share `s2` (`OpenSnapshotBackend.spec`'s). (T1, 2026-12-05, decided by etcd-grove-03 #50 7438529639) The
update receives the old backend's `Close` commit witness (`recClosedM γo t`: `recClosed γo` in crash mode), so that a
caller can take the old record out of its commit invariant (`cmtKc_take`) at the rename's commit. ((a), 2026-12-05,
etcd-grove-03 #50 7440876005) With `OpenSnapshotBackend.spec`: the update receives the snapshot file (`fun i => onFs
(bbolt.fileHoldsMDurS i D)`), the continuation the renamed name with what the update leaves (`fileAtI … c2 is Qr`).
((J1), 2026-12-05, etcd-grove-03 #50 7442029890, ledger) With `OpenSnapshotBackend.spec`: the backend path's directory
named, `J`, chosen by the bundle's maker (`∃ J`): the claim `bPathQ γd … c2 J`, the update at `J`, the continuation over
the renamed name at `J`. ((O2′), 2026-12-05, provisional OK coordinator-E #50 7446561541, ledger) With
`OpenSnapshotBackend.spec`: the continuation's renamed name durable (`fileAtID`). This matches Go: the rename is durable only after the directory's fsync, which `OpenSnapshotBackend` does
(`server/storage/backend.go:75`, `syncDir(filepath.Dir(cfg.BackendPath()))` right after the `os.Rename` of line 71;
`syncDir`, lines 128-133, `fileutil.Fsync` of the directory; the etcd pin `d60ae0595`). ((M1), 2026-12-05, coordinator-E
#50 7447471832, ledger) With `OpenSnapshotBackend.spec`: the mode a family over the renamed inode (`bm : Fs.Ino →
BMode`), `openPre` at every mode of it, the continuation's file input at `bm is`. -/
def rsbRecPreM (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bo hk : Loc) (md : SnapshotMetadataM)
    (γo : BNames) (P0 : BParams) (W0 Pk0 X Y : IProp GF) (t : Option Fs.Ino)
    (P : BParams) (D : Data) (W Pk K : BNames → IProp GF) (γd : VDB) (R' : IProp GF)
    (c2 : Qp) (s2 : Option Qp) (bm : Fs.Ino → BModeF HasLC.hasLC GF)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (Qr Rp : Fs.Ino → IProp GF) : IProp GF :=
  -- (D11 (b) layer 2, ledger 2026-12-11 "the backend's commit chain") the old backend at the stop request's held
  -- resources `Pkh0 Sv0` (`backend.Close.spec`'s)
  iprop(∃ (Pkh0 Sv0 : IProp GF) (Hk0 : Data → IProp GF), isBackendS γo P0 W0 Pk0 Pkh0 Sv0 bo (fun _ => iprop(True)) Hk0 ∗
    isStopChansM γo P0 W0 Pk0 bo t ∗ bOpen γo 1 ∗ X ∗
    commitReq γo P0 Pk0 Pkh0 Sv0 bo X Y (fun _ => iprop(True)) Hk0 ∗
    snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') D R' ∗
    (∀ is : Fs.Ino, openPre cfg (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk)
      P D W Pk K (bm is)) ∗
    ∃ J : Fs.Ino, bPathQ γd (config.backendPathOf cfg.DataDir') c2 J ∗
    (recClosedM γo t -∗
      renStep (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') (config.backendPathOf cfg.DataDir') γd none s2 J
        (fun i => onFs (bbolt.fileHoldsMDurS i D)) Qr) ∗
    (∀ is : Fs.Ino, fileAtID (config.backendPathOf cfg.DataDir') c2 is J Qr -∗
      renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') (config.backendPathOf cfg.DataDir') -∗
      |NC={⊤}=> (newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc Qo P W Pk (bm is) ∗ Rp is)))

/-- (M′, #92 H7-restcrash 2026-12-09, ledger "M′") **`rsbRecPreM` at the snapshot file's token at code's fraction
`c1`** (`RecoverSnapshotBackend.spec`'s): `OpenSnapshotBackend.spec`'s `snapHeldQ … c1 F R'`, with what the caller lends
of the file `F`, and the update adding the caller's share `s1` (`renStep … s1 s2 J F Qr`). `rsbRecPreM` (its text
unchanged) gives it at `1 none` and the settled durable file (`rsbRecPreM_Q`). ((a‴), #92 H7-lend 2026-12-09) The token's
directory `js` named (the bundle's), the update given `js = J` (`OpenSnapshotBackend.spec`'s). (T+B1, #92 H7-D10e 2026-12-09, ledger
"T") The update also receives the data `D0` the old backend closed with (`recClosedAtM γo t D0`, `Close`'s witness at
it) and the caller's tie `Tie D0` (the spec's tie law, at the stopped view): `RecoverSnapshotBackend` compared the index
of `D0` (`backend.go`: the read at `:109`, the comparison at `:111`, `Close` at `:116`, no index write between).
`rsbRecPreM`'s update ignores both (`rsbRecPreM_Q`, at every `Tie`). -/
def rsbRecPreMQ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bo hk : Loc) (md : SnapshotMetadataM)
    (γo : BNames) (P0 : BParams) (W0 Pk0 X Y : IProp GF) (t : Option Fs.Ino)
    (P : BParams) (D : Data) (W Pk K : BNames → IProp GF) (γd : VDB) (R' : IProp GF)
    (c1 : Qp) (s1 : Option Qp) (F : Fs.Ino → IProp GF)
    (c2 : Qp) (s2 : Option Qp) (bm : Fs.Ino → BModeF HasLC.hasLC GF)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (Qr Rp : Fs.Ino → IProp GF) (Tie : Data → Prop) :
    IProp GF :=
  -- (D11 (b) layer 2, ledger 2026-12-11 "the backend's commit chain") the old backend at the stop request's held
  -- resources `Pkh0 Sv0` (`backend.Close.spec`'s)
  iprop(∃ (Pkh0 Sv0 : IProp GF) (Hk0 : Data → IProp GF), isBackendS γo P0 W0 Pk0 Pkh0 Sv0 bo (fun _ => iprop(True)) Hk0 ∗
    isStopChansM γo P0 W0 Pk0 bo t ∗ bOpen γo 1 ∗ X ∗
    commitReq γo P0 Pk0 Pkh0 Sv0 bo X Y (fun _ => iprop(True)) Hk0 ∗
    (∀ is : Fs.Ino, openPre cfg (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk)
      P D W Pk K (bm is)) ∗
    ∃ js : Fs.Ino, snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') c1 js F R' ∗
    ∃ J : Fs.Ino, bPathQ γd (config.backendPathOf cfg.DataDir') c2 J ∗
    (∀ D0 : Data, recClosedAtM γo t D0 -∗ ⌜Tie D0⌝ -∗ ⌜js = J⌝ -∗
      renStepG (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') (config.backendPathOf cfg.DataDir') γd c1 s1 s2 J
        F Qr) ∗
    (∀ is : Fs.Ino, fileAtID (config.backendPathOf cfg.DataDir') c2 is J Qr -∗
      renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') (config.backendPathOf cfg.DataDir') -∗
      |NC={⊤}=> (newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc Qo P W Pk (bm is) ∗ Rp is)))

/-- (M′) **The plain bundle at the whole token** (`snapHeldQ_one`). -/
theorem rsbRecPreM_Q (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bo hk : Loc) (md : SnapshotMetadataM)
    (γo : BNames) (P0 : BParams) (W0 Pk0 X Y : IProp GF) (t : Option Fs.Ino)
    (P : BParams) (D : Data) (W Pk K : BNames → IProp GF) (γd : VDB) (R' : IProp GF)
    (c2 : Qp) (s2 : Option Qp) (bm : Fs.Ino → BModeF HasLC.hasLC GF)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (Qr Rp : Fs.Ino → IProp GF) (Tie : Data → Prop) :
    rsbRecPreM (GF := GF) cfg bo hk md γo P0 W0 Pk0 X Y t P D W Pk K γd R' c2 s2 bm Qc Qo Qr Rp ⊢
      rsbRecPreMQ cfg bo hk md γo P0 W0 Pk0 X Y t P D W Pk K γd R' 1 none (fun i => onFs (bbolt.fileHoldsMDurS i D))
        c2 s2 bm Qc Qo Qr Rp Tie := by
  unfold rsbRecPreM rsbRecPreMQ
  iintro ⟨%Pkh0, %Sv0, %HkC0, #HB, HSC, Hopen, HX, Hreq, Hheld, Hopre, %J, Hpath, Hupd, Hcont⟩
  icases (snapHeldQ_one _ _ _).2 $$ Hheld with ⟨%js, Hheld⟩
  iexists Pkh0, Sv0
  iframe HB HSC Hopen HX Hreq Hopre
  iexists js
  iframe Hheld
  iexists J
  iframe Hpath Hcont
  -- (T+B1) the update at the closed data, the tie ignored
  iintro %D0 #Hra - %_
  iapply renStep_drop
  iapply Hupd
  iapply recClosedM_of_at γo t D0 $$ Hra

/-- The plain caller's bundle is the plain mode's, at the plain update and continuation. -/
theorem rsbRecPre_M (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bo hk : Loc) (md : SnapshotMetadataM)
    (γo : BNames) (P0 : BParams) (W0 Pk0 X Y : IProp GF) (t : Option Fs.Ino)
    (P : BParams) (D : Data) (W Pk K : BNames → IProp GF) (γd : VDB) (R' : IProp GF) :
    rsbRecPre (GF := GF) cfg bo hk md γo P0 W0 Pk0 X Y t P D W Pk K γd R' ⊢
      rsbRecPreM cfg bo hk md γo P0 W0 Pk0 X Y t P D W Pk K γd R' 1 none (fun _ => .plain) (fun _ => iprop(True)) (fun _ => iprop(True))
        (fun i => onFs (bbolt.fileHoldsMDurS i D)) (fun _ => iprop(True)) := by
  unfold rsbRecPre rsbRecPreM
  iintro ⟨%Pkh0, %Sv0, %HkC0, #HB, HSC, Hopen, HX, Hreq, Hheld, Hpath, Hopre⟩
  iexists Pkh0, Sv0
  iframe HB HSC Hopen HX Hreq Hheld
  isplitl [Hopre]
  · iintro %_
    iexact Hopre
  icases (bPath_bPathQ _ _).1 $$ Hpath with ⟨%J, Hpath⟩
  iexists J
  iframe Hpath
  isplitr
  · iintro -
    iapply renStep_plain
  · iintro %is Hf - Hnc
    imodintro
    iframe Hnc
    isplitl
    rotate_left
    · itrivial
    simp only [newFileM]
    iapply fileAt_fileHolds
    iapply fileAtI_durS_fileAt
    iapply fileAtID_fileAtI $$ Hf

/-- `RecoverSnapshotBackend(cfg, oldbe,
snapshot, beExist, hooks)` for the snapshot `sn` whose metadata is `md` (read, given back), the old
backend `bo`, whose stored consistent index is `c`: when `beExist`, its meta view `View` (`isMetaBackend`,
with the reader's token `RT`) reads `c` at every read (a persistent read, as `bootstrapWALFromSnapshot.spec`'s
view premise); else `c = 0`. The recovery branch's resources (`rsbRecPre`) come from the caller's wand,
which may only be applied when the branch is taken (`c < md.Index`), and which takes the reader's token
back (it carries a share of the old backend's open token, which `Close` takes whole); what else the wand
gives, `Kr`, comes back in the recovery post.

The post: the metadata back, and either the skip (`md.Index ≤ c`: `oldbe` and `nil` returned, `RT` back),
or the recovery (`c < md.Index`): the old backend's stop (`Close`'s post: `Y`, the stopped view at some
data, closed or the close failed, `¬ dbCloseOk`) and `OpenSnapshotBackend`'s post at a fresh snapshotter
of the data directory's snapshot directory (success: the new backend over `D`, with its hooks, the claim
on the backend path, `R'`, its file and the durable rename; error: `nil`, the snapshotter's directory read
or the rename failed, the file and the old claim back). (bootstrap restart S4-A, 2026-12-02) The metadata is
held at its wire content `o` (`smOptCC`), whose model is `md`: `recoverSnapshot`'s conf state, a clone of a WAL
record's, may carry unknown fields, which `smOpt` does not admit (`smOpt_smOptCC` and `smOptCC_smOpt` convert
a metadata `smOpt` holds); until then `smOpt mp dq' md`. (B4-R R4 point 3, Q3, 2026-12-05, decided by
etcd-grove-03, ledger) Generalized in place with `OpenSnapshotBackend.spec`: the wand gives `rsbRecPreM` (the open in
the mode `bm`, the caller's update at the rename's commit, the open's file input), the success post's open part is
`newPostKM … bm.tagOf` and `openOutM … bm`; the plain caller's statement is `RecoverSnapshotBackend.spec_plain`
(`RecoverSnapshotBackendPlain.lean`, derived): today's. (B4-R R4 point 3, (F), 2026-12-05) With
`OpenSnapshotBackend.spec`: the backend path's claim at code's `c2` and the caller's share `s2` (`rsbRecPreM`'s, and the
error post's `bPathQ`). (S4-A, 2026-12-02, the recovery wand's leak) A
held resource `Rh`, given beside the wand, which the wand takes on the recovery branch and the skip post
returns: what the caller lends the recovery (the old backend's whole open token, its stop resources) is not
lost when the recovery does not happen; until then the skip lost the wand and what it held. ((M1), 2026-12-05,
coordinator-E #50 7447471832, ledger) With `OpenSnapshotBackend.spec`: the mode a family over the renamed inode
(`rsbRecPreM`'s `bm : Fs.Ino → BMode`), the success post at the renamed inode (`∃ is`, `(bm is).tagOf`, `bm is`). (M′,
#92 H7-restcrash 2026-12-09, ledger "M′") With `OpenSnapshotBackend.spec`: the snapshot file's token at code's `c1`
(`fracRest c1 s1`, `rsbRecPreMQ`'s `c1 s1 F`), the error post's `snapHeldQ … c1 F R'`. (T+B1, #92 H7-D10e 2026-12-09,
ledger "T") **A caller-chosen tie on the closed data**: the caller's persistent law gives `Tie D0` at the stopped view
of any data `D0`, on the recovery branch (`c < md.Index`, the code's comparison, `backend.go:111`), with its frame `Kr`
lent and given back; the update receives it (`rsbRecPreMQ`'s `Tie`). A caller with no tie takes `Tie := fun _ => True`. -/
abbrev storage.RecoverSnapshotBackend.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bo sn mp hk : Loc) (dq dq' : DFrac)
    (md : SnapshotMetadataM) (o : Option SnapMetaC) (beExist : Bool) (c : w64)
    (E : CoPset) (View : MetaCI → IProp GF) (RT BL : IProp GF)
    (γo : BNames) (P0 : BParams) (W0 Pk0 X Y : IProp GF) (t : Option Fs.Ino)
    (P : BParams) (D : Data) (W Pk K : BNames → IProp GF) (γd : VDB) (R' Kr Rh : IProp GF)
    (c1 : Qp) (s1 : Option Qp) (F : Fs.Ino → IProp GF)
    (c2 : Qp) (s2 : Option Qp) (bm : Fs.Ino → BModeF HasLC.hasLC GF)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (Qr Rp : Fs.Ino → IProp GF) (Tie : Data → Prop),
  cfg.DataDir'.length < 2 ^ 60 →
  -- (bootstrap restart S4-A, 2026-12-02) the metadata at its wire content `o`, whose model is `md`
  (o.map SnapMetaC.model).getD metaZero = md →
  -- (M′) code's fraction `c1` of the snapshot file's name claim, the caller's share `s1`
  fracRest c1 s1 →
  -- (B4-R R4 point 3, (F)) code's fraction `c2` of the backend path's claim, the caller's row share `s2`
  fracRest c2 s2 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗ zapLoggerOk cfg.Logger' ∗
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOptCC mp dq' o ∗
      (if beExist then
        iprop(isMetaBackend (rsbBe bo) E View RT BL ∗ RT ∗
          □ (|={⊤,E}=> ∃ m : MetaCI, View m ∗ ⌜m.1 = c⌝ ∗ (View m ={E,⊤}=∗ True)))
       else iprop(⌜c = W64 0⌝)) ∗ Rh ∗
      (⌜uint.Z c < uint.Z md.Index'⌝ -∗ (if beExist then RT else iprop(True)) -∗ Rh -∗
        rsbRecPreMQ cfg bo hk md γo P0 W0 Pk0 X Y t P D W Pk K γd R' c1 s1 F c2 s2 bm Qc Qo Qr Rp Tie ∗ Kr) ∗
      -- (T+B1) the caller's tie on the closed data, on the recovery branch, the frame `Kr` lent
      □ (∀ D0 : Data, ⌜uint.Z c < uint.Z md.Index'⌝ -∗ bStopView γo P0 W0 Pk0 D0 ∗ Kr ={⊤}=∗
          bStopView γo P0 W0 Pk0 D0 ∗ Kr ∗ ⌜Tie D0⌝) }}
    (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.RecoverSnapshotBackend))
      (Val #cfg)) (Val #(rsbBe bo))) (Val #sn)) (Val #beExist)) (Val #hk))
  {{ (be err : GoInterface), RET (PairV #be #err);
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOptCC mp dq' o ∗
      ((⌜uint.Z md.Index' ≤ uint.Z c ∧ be = rsbBe bo ∧ err = GoInterface.nil⌝ ∗
          (if beExist then RT else iprop(True)) ∗ Rh) ∨
       (⌜uint.Z c < uint.Z md.Index'⌝ ∗ Y ∗ Kr ∗
          (∃ D0 : Data, bStopView γo P0 W0 Pk0 D0 ∗ (bClosedM γo t D0 ∨ ⌜¬ dbCloseOk⌝)) ∗
          ((⌜err = GoInterface.nil⌝ ∗ ∃ (is : Fs.Ino) (b : Loc) (γ : BNames) (i0 : Fs.Ino),
              ⌜be = rsbBe b⌝ ∗ newPostKM γ P W Pk K b D ((bm is).at i0).tagOf ∗
              hooksAt b (interface.mkOk (go.GoType.PointerType
                go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk) ∗
              openOutM (config.backendPathOf cfg.DataDir') γ P W Pk cfg.UnsafeNoFsync' Qo i0 (bm is) ∗ R' ∗ Rp is ∗
              bFile γ (config.backendPathOf cfg.DataDir') ∗
              renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index')
                (config.backendPathOf cfg.DataDir')) ∨
           (⌜err ≠ GoInterface.nil ∧ be = GoInterface.nil ∧ ∃ ss : Loc,
              ¬ (snap.dirReadOk ss ∧ renameOk (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index')
                (config.backendPathOf cfg.DataDir'))⌝ ∗
              (∃ js : Fs.Ino, snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') c1 js F R') ∗
              ∃ J : Fs.Ino, bPathQ γd (config.backendPathOf cfg.DataDir') c2 J)))) }}

/-- (I-B, I-L, Track (ii), 2026-12-13) **`rsbRecPreMQ` at the old backend's lock resource `Pr0` and the new backend's
opener `(Pr, Hk)`**: `isBackendS`, `isStopChansM`, and `commitReq` at `Pr0`, and `openPreR` at `Pr Hk`. `rsbRecPreMQ`
gives it at the trivial ones (`rsbRecPreMQ_Pr`, via `openPreR_of_openPre`). -/
def rsbRecPreMQPr (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bo hk : Loc) (md : SnapshotMetadataM)
    (γo : BNames) (P0 : BParams) (W0 Pk0 X Y : IProp GF) (t : Option Fs.Ino)
    (P : BParams) (D : Data) (W Pk K : BNames → IProp GF) (γd : VDB) (R' : IProp GF)
    (c1 : Qp) (s1 : Option Qp) (F : Fs.Ino → IProp GF)
    (c2 : Qp) (s2 : Option Qp) (bm : Fs.Ino → BModeF HasLC.hasLC GF)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (Qr Rp : Fs.Ino → IProp GF) (Tie : Data → Prop)
    (Pr0 : GMap GoString BktData → IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF) :
    IProp GF :=
  iprop(∃ (Pkh0 Sv0 : IProp GF) (Hk0 : Data → IProp GF), isBackendS γo P0 W0 Pk0 Pkh0 Sv0 bo Pr0 Hk0 ∗
    isStopChansM γo P0 W0 Pk0 bo t Pr0 ∗ bOpen γo 1 ∗ X ∗
    commitReq γo P0 Pk0 Pkh0 Sv0 bo X Y Pr0 Hk0 ∗
    (∀ is : Fs.Ino, openPreR cfg (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk)
      P D W Pk K (bm is) Pr Hk) ∗
    ∃ js : Fs.Ino, snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') c1 js F R' ∗
    ∃ J : Fs.Ino, bPathQ γd (config.backendPathOf cfg.DataDir') c2 J ∗
    (∀ D0 : Data, recClosedAtM γo t D0 -∗ ⌜Tie D0⌝ -∗ ⌜js = J⌝ -∗
      renStepG (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') (config.backendPathOf cfg.DataDir') γd c1 s1 s2 J
        F Qr) ∗
    (∀ is : Fs.Ino, fileAtID (config.backendPathOf cfg.DataDir') c2 is J Qr -∗
      renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') (config.backendPathOf cfg.DataDir') -∗
      |NC={⊤}=> (newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc Qo P W Pk (bm is) ∗ Rp is)))

/-- (I-B, I-L, Track (ii)) **`rsbRecPreMQ` gives `rsbRecPreMQPr` at the trivial `Pr0`, `Pr`, `Hk`** (`openPreR_of_openPre`). -/
theorem rsbRecPreMQ_Pr (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bo hk : Loc) (md : SnapshotMetadataM)
    (γo : BNames) (P0 : BParams) (W0 Pk0 X Y : IProp GF) (t : Option Fs.Ino)
    (P : BParams) (D : Data) (W Pk K : BNames → IProp GF) (γd : VDB) (R' : IProp GF)
    (c1 : Qp) (s1 : Option Qp) (F : Fs.Ino → IProp GF)
    (c2 : Qp) (s2 : Option Qp) (bm : Fs.Ino → BModeF HasLC.hasLC GF)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (Qr Rp : Fs.Ino → IProp GF) (Tie : Data → Prop) :
    rsbRecPreMQ (GF := GF) cfg bo hk md γo P0 W0 Pk0 X Y t P D W Pk K γd R' c1 s1 F c2 s2 bm Qc Qo Qr Rp Tie ⊢
      rsbRecPreMQPr cfg bo hk md γo P0 W0 Pk0 X Y t P D W Pk K γd R' c1 s1 F c2 s2 bm Qc Qo Qr Rp Tie
        (fun _ => iprop(True)) (fun _ _ => iprop(True)) (fun _ _ => iprop(True)) := by
  unfold rsbRecPreMQ rsbRecPreMQPr
  iintro ⟨%Pkh0, %Sv0, %HkC0, #HB, HSC, Hopen, HX, Hreq, Hopre, %js, Hheld, %J, Hpath, Hupd, Hcont⟩
  iexists Pkh0, Sv0, HkC0
  iframe HB HSC Hopen HX Hreq
  isplitl [Hopre]
  · iintro %is
    iapply openPreR_of_openPre
    iapply Hopre
  iexists js
  iframe Hheld
  iexists J
  iframe Hpath Hupd Hcont

/-- (I-B, I-L, Track (ii), 2026-12-13) **`RecoverSnapshotBackend` at the old backend's lock resource `Pr0` and the new
backend's `(Pr, Hk)`**: `RecoverSnapshotBackend.spec` with `rsbRecPreMQPr … Pr0 Pr Hk` in the recovery wand, and
`newPostKM … Pr Hk` and `openOutM … Pr Hk` in the recovery success post. `RecoverSnapshotBackend.spec` is its corollary
at `Pr0 := True, Pr := True, Hk := True` (`spec_of_Pr`). -/
abbrev storage.RecoverSnapshotBackend.specPr : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bo sn mp hk : Loc) (dq dq' : DFrac)
    (md : SnapshotMetadataM) (o : Option SnapMetaC) (beExist : Bool) (c : w64)
    (E : CoPset) (View : MetaCI → IProp GF) (RT BL : IProp GF)
    (γo : BNames) (P0 : BParams) (W0 Pk0 X Y : IProp GF) (t : Option Fs.Ino)
    (P : BParams) (D : Data) (W Pk K : BNames → IProp GF) (γd : VDB) (R' Kr Rh : IProp GF)
    (c1 : Qp) (s1 : Option Qp) (F : Fs.Ino → IProp GF)
    (c2 : Qp) (s2 : Option Qp) (bm : Fs.Ino → BModeF HasLC.hasLC GF)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (Qr Rp : Fs.Ino → IProp GF) (Tie : Data → Prop)
    (Pr0 : GMap GoString BktData → IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF),
  cfg.DataDir'.length < 2 ^ 60 →
  (o.map SnapMetaC.model).getD metaZero = md →
  fracRest c1 s1 →
  fracRest c2 s2 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗ zapLoggerOk cfg.Logger' ∗
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOptCC mp dq' o ∗
      (if beExist then
        iprop(isMetaBackend (rsbBe bo) E View RT BL ∗ RT ∗
          □ (|={⊤,E}=> ∃ m : MetaCI, View m ∗ ⌜m.1 = c⌝ ∗ (View m ={E,⊤}=∗ True)))
       else iprop(⌜c = W64 0⌝)) ∗ Rh ∗
      (⌜uint.Z c < uint.Z md.Index'⌝ -∗ (if beExist then RT else iprop(True)) -∗ Rh -∗
        rsbRecPreMQPr cfg bo hk md γo P0 W0 Pk0 X Y t P D W Pk K γd R' c1 s1 F c2 s2 bm Qc Qo Qr Rp Tie Pr0 Pr Hk ∗ Kr) ∗
      □ (∀ D0 : Data, ⌜uint.Z c < uint.Z md.Index'⌝ -∗ bStopView γo P0 W0 Pk0 D0 ∗ Kr ={⊤}=∗
          bStopView γo P0 W0 Pk0 D0 ∗ Kr ∗ ⌜Tie D0⌝) }}
    (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.RecoverSnapshotBackend))
      (Val #cfg)) (Val #(rsbBe bo))) (Val #sn)) (Val #beExist)) (Val #hk))
  {{ (be err : GoInterface), RET (PairV #be #err);
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOptCC mp dq' o ∗
      ((⌜uint.Z md.Index' ≤ uint.Z c ∧ be = rsbBe bo ∧ err = GoInterface.nil⌝ ∗
          (if beExist then RT else iprop(True)) ∗ Rh) ∨
       (⌜uint.Z c < uint.Z md.Index'⌝ ∗ Y ∗ Kr ∗
          (∃ D0 : Data, bStopView γo P0 W0 Pk0 D0 ∗ (bClosedM γo t D0 ∨ ⌜¬ dbCloseOk⌝)) ∗
          ((⌜err = GoInterface.nil⌝ ∗ ∃ (is : Fs.Ino) (b : Loc) (γ : BNames) (i0 : Fs.Ino),
              ⌜be = rsbBe b⌝ ∗ newPostKM γ P W Pk K b D ((bm is).at i0).tagOf Pr Hk ∗
              hooksAt b (interface.mkOk (go.GoType.PointerType
                go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk) ∗
              openOutM (config.backendPathOf cfg.DataDir') γ P W Pk cfg.UnsafeNoFsync' Qo i0 (bm is) Pr Hk ∗ R' ∗ Rp is ∗
              bFile γ (config.backendPathOf cfg.DataDir') ∗
              renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index')
                (config.backendPathOf cfg.DataDir')) ∨
           (⌜err ≠ GoInterface.nil ∧ be = GoInterface.nil ∧ ∃ ss : Loc,
              ¬ (snap.dirReadOk ss ∧ renameOk (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index')
                (config.backendPathOf cfg.DataDir'))⌝ ∗
              (∃ js : Fs.Ino, snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') c1 js F R') ∗
              ∃ J : Fs.Ino, bPathQ γd (config.backendPathOf cfg.DataDir') c2 J)))) }}

open Iris.ProofMode in
/-- (I-B, I-L, Track (ii)) **`RecoverSnapshotBackend.spec` is `specPr`'s corollary** at `Pr0 := True, Pr := True, Hk := True`. -/
theorem storage.RecoverSnapshotBackend.spec_of_Pr
    (h : storage.RecoverSnapshotBackend.specPr (GF := GF) (hG := hG)) :
    storage.RecoverSnapshotBackend.spec (GF := GF) (hG := hG) := by
  intro _ _ cfg bo sn mp hk dq dq' md o beExist c E View RT BL γo P0 W0 Pk0 X Y t P D W Pk K γd R' Kr Rh
    c1 s1 F c2 s2 bm Qc Qo Qr Rp Tie hdd hmo hc1 hc2
  iintro %Φ ⟨Hpkg, Hlg, Hmdp, Hsm, Hbe, HRh, Hwand, Htie⟩ HΦ
  wp_apply (h cfg bo sn mp hk dq dq' md o beExist c E View RT BL γo P0 W0 Pk0 X Y t P D W Pk K γd R' Kr Rh
      c1 s1 F c2 s2 bm Qc Qo Qr Rp Tie (fun _ => iprop(True)) (fun _ _ => iprop(True)) (fun _ _ => iprop(True))
      hdd hmo hc1 hc2) $$ [Hpkg Hlg Hmdp Hsm Hbe HRh Hwand Htie] as %be %err Hpost
  · iframe Hpkg Hlg Hmdp Hsm Hbe HRh Htie
    iintro %hlt HRT HRh
    icases Hwand $$ %hlt HRT HRh with ⟨Hpre, HKr⟩
    iframe HKr
    iapply rsbRecPreMQ_Pr $$ Hpre
  iapply HΦ
  iexact Hpost

/-- (I-B, W06) `storage.RecoverSnapshotBackend.specPr` preserving idle `rbOwnIn` (`newPostKMIn`). -/
abbrev storage.RecoverSnapshotBackend.specPrIn : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bo sn mp hk : Loc) (dq dq' : DFrac)
    (md : SnapshotMetadataM) (o : Option SnapMetaC) (beExist : Bool) (c : w64)
    (E : CoPset) (View : MetaCI → IProp GF) (RT BL : IProp GF)
    (γo : BNames) (P0 : BParams) (W0 Pk0 X Y : IProp GF) (t : Option Fs.Ino)
    (P : BParams) (D : Data) (W Pk K : BNames → IProp GF) (γd : VDB) (R' Kr Rh : IProp GF)
    (c1 : Qp) (s1 : Option Qp) (F : Fs.Ino → IProp GF)
    (c2 : Qp) (s2 : Option Qp) (bm : Fs.Ino → BModeF HasLC.hasLC GF)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (Qr Rp : Fs.Ino → IProp GF) (Tie : Data → Prop)
    (Pr0 : GMap GoString BktData → IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF),
  cfg.DataDir'.length < 2 ^ 60 →
  (o.map SnapMetaC.model).getD metaZero = md →
  fracRest c1 s1 →
  fracRest c2 s2 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗ zapLoggerOk cfg.Logger' ∗
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOptCC mp dq' o ∗
      (if beExist then
        iprop(isMetaBackend (rsbBe bo) E View RT BL ∗ RT ∗
          □ (|={⊤,E}=> ∃ m : MetaCI, View m ∗ ⌜m.1 = c⌝ ∗ (View m ={E,⊤}=∗ True)))
       else iprop(⌜c = W64 0⌝)) ∗ Rh ∗
      (⌜uint.Z c < uint.Z md.Index'⌝ -∗ (if beExist then RT else iprop(True)) -∗ Rh -∗
        rsbRecPreMQPr cfg bo hk md γo P0 W0 Pk0 X Y t P D W Pk K γd R' c1 s1 F c2 s2 bm Qc Qo Qr Rp Tie Pr0 Pr Hk ∗ Kr) ∗
      □ (∀ D0 : Data, ⌜uint.Z c < uint.Z md.Index'⌝ -∗ bStopView γo P0 W0 Pk0 D0 ∗ Kr ={⊤}=∗
          bStopView γo P0 W0 Pk0 D0 ∗ Kr ∗ ⌜Tie D0⌝) }}
    (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.RecoverSnapshotBackend))
      (Val #cfg)) (Val #(rsbBe bo))) (Val #sn)) (Val #beExist)) (Val #hk))
  {{ (be err : GoInterface), RET (PairV #be #err);
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOptCC mp dq' o ∗
      ((⌜uint.Z md.Index' ≤ uint.Z c ∧ be = rsbBe bo ∧ err = GoInterface.nil⌝ ∗
          (if beExist then RT else iprop(True)) ∗ Rh) ∨
       (⌜uint.Z c < uint.Z md.Index'⌝ ∗ Y ∗ Kr ∗
          (∃ D0 : Data, bStopView γo P0 W0 Pk0 D0 ∗ (bClosedM γo t D0 ∨ ⌜¬ dbCloseOk⌝)) ∗
          ((⌜err = GoInterface.nil⌝ ∗ ∃ (is : Fs.Ino) (b : Loc) (γ : BNames) (i0 : Fs.Ino),
              ⌜be = rsbBe b⌝ ∗ newPostKMIn γ P W Pk K b D ((bm is).at i0).tagOf Pr Hk ∗
              hooksAt b (interface.mkOk (go.GoType.PointerType
                go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk) ∗
              openOutM (config.backendPathOf cfg.DataDir') γ P W Pk cfg.UnsafeNoFsync' Qo i0 (bm is) Pr Hk ∗ R' ∗ Rp is ∗
              bFile γ (config.backendPathOf cfg.DataDir') ∗
              renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index')
                (config.backendPathOf cfg.DataDir')) ∨
           (⌜err ≠ GoInterface.nil ∧ be = GoInterface.nil ∧ ∃ ss : Loc,
              ¬ (snap.dirReadOk ss ∧ renameOk (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index')
                (config.backendPathOf cfg.DataDir'))⌝ ∗
              (∃ js : Fs.Ino, snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') c1 js F R') ∗
              ∃ J : Fs.Ino, bPathQ γd (config.backendPathOf cfg.DataDir') c2 J)))) }}

end spec

end EtcdGrove
end Perennial
