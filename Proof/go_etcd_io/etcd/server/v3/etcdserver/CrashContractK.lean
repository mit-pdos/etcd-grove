/-
**`bootstrap`'s crash contract over the keep slot's lent rows: the target text** (B4-R R10, 2026-12-06; ledger
"`bootstrapCrashContractK`: `bootstrapCrashContract`'s `.kept`/`.recover` over the slot's lent rows"; etcd-grove-03
#50 7453997344, rulings (W) coordinator-E #50 7456282612, (H) and (L) etcd-grove-03 #50 7456297652). Lean-first.

`bootstrapCrashContract` (`InvCrashImage.lean`) hands `bootstrap` the files whole (`srvFilesRTA`) and posts the plain
`bootOkR`. A crash-mode restart keeps its files in the keep slot's rows (`srvFilesLent`, `srvKeepRestart_alloc`), so
that contract cannot be instantiated from the slot. `bootstrapCrashContractK` is its restatement over the rows:

* **pre**, in place of `srvFilesRTA … ∗ (∃ qp, walAreaHeld a qp)`: the rows lent (`srvFilesLent Nk Wt (srvRowsT id B KT
  KB) (srvRowsP dd B KP KB)`, generic in the payload `KT KP KB`) with code's witness at `⟨.files false, .settled⟩`, the
  WAL files' code-held part `walFilesH B.a`, the area's share, code's half of the backend path's claim (`nameAtFQJ …
  srvRowShare B.i0 B.J`), the open's certificate law `bootIcLaw` at the crash mode `srvBootMd0`, and (L) the backend's
  laws as premises, as `bootstrapBackend.specRestartAtM` takes them: the kept open's file input (both cases), and in
  `.recover` the stop law and the `□` recovery law at the WAL snapshot's pair, with the caller's resource `Kp` and the
  snapshot opens' certificate laws. etcd-grove-03's dist/crash caller discharges them (`srvOpen0Lent`, `srvStopLent`,
  `crashK.srvRecLawK`);
* **post**: `bootOkRK … (some B.i0)` (resp. `(some is)`) at the open WAL `h` (`hw := some h`, ruling (H)) with the tie
  `h.toWalA = B.a ∧ h.γ.inc = B.iw ∧ h.md = walMetaEnc id B.cid` stated outside, and code's witness at
  `⟨.handle, .open0⟩` (resp. `⟨.handle, .open1 j⟩`).

Everything else is `bootstrapCrashContract`'s (whose docstrings say why each conjunct is there). Not yet proved: its
proof needs crash-mode cores over `specRestartAtM` and the lent WAL callees (`wal.Unsaved`, the directory probe,
`openWALFromSnapshot`/`wal.Open`, `ReadAll`, `RecordSnapshotDrop`), so `bootstrapCrashContract` keeps its proof path
(`bootstrapCrashContract_of_core`) and its users until then. Open: the revival's take in crash mode (its law needs the
taken file's image, R7's gap 3), not among the three laws. No axiom reaches this module.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCrashImage
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendRestartAt

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section boot
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- **The kept backend's crash-mode open** (`specRestartAtM`'s `md0` at the slot's rows): the image's file `B.i0`, the
old generation's payload `KB B.γr`, the certificate `IC0` saved at `gic0`, the crashed-side token `B.γt`. -/
def srvBootMd0 (B : SrvRowsB GF) (KB : GName → Data → Data → IProp GF) (hKB : ∀ g Dl Dn, Timeless (KB g Dl Dn))
    (IC0 : Data → IProp GF) (gic0 : GName) : BMode HasLC.hasLC GF :=
  .crash B.i0 (KB B.γr) IC0 gic0 B.γt rfl (fun Dl Dn => hKB B.γr Dl Dn)

/-- **The snapshot backend's crash-mode opens, over the renamed inode** (`specRestartAtM`'s `bmJ` at the slot's rows,
as dist/crash's `srvRecMode`): the renamed file `is`, the new generation's payload `KB B.γr1`, the certificate `IC1`
saved at `gic1`, the crashed-side token `B.γt1`. -/
def srvBootMd1 (B : SrvRowsB GF) (KB : GName → Data → Data → IProp GF) (hKB : ∀ g Dl Dn, Timeless (KB g Dl Dn))
    (IC1 : Data → IProp GF) (gic1 : GName) : Fs.Ino → BMode HasLC.hasLC GF :=
  fun is => .crash is (KB B.γr1) IC1 gic1 B.γt1 rfl (fun Dl Dn => hKB B.γr1 Dl Dn)

theorem srvBootMd0_tagOf (B : SrvRowsB GF) (KB : GName → Data → Data → IProp GF)
    (hKB : ∀ g Dl Dn, Timeless (KB g Dl Dn)) (IC0 : Data → IProp GF) (gic0 : GName) :
    (srvBootMd0 B KB hKB IC0 gic0).tagOf = some B.i0 := rfl

theorem srvBootMd1_tagOf (B : SrvRowsB GF) (KB : GName → Data → Data → IProp GF)
    (hKB : ∀ g Dl Dn, Timeless (KB g Dl Dn)) (IC1 : Data → IProp GF) (gic1 : GName) (is : Fs.Ino) :
    (srvBootMd1 B KB hKB IC1 gic1 is).tagOf = some is := rfl

/-- **The kept open's file input, lent from the rows** (law (L1); `specRestartAtM`'s `Fx -∗ newFileM … md0`; dist/crash:
`srvOpen0Lent`): code's witness at `⟨w, .settled⟩` and its half of the backend path's claim give the crash-mode open's
file input over the rows' data `B.Dn`, whose commit leaves the witness at `⟨w, .open0⟩` with code's half. -/
def srvOpen0Law (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Wt : RowPh → IProp GF) (B : SrvRowsB GF)
    (md0 : BMode HasLC.hasLC GF) : IProp GF :=
  iprop(□ ∀ (w : WalPh) (P : BParams) (W Pk : BNames → IProp GF),
    Wt ⟨w, .settled⟩ -∗ onFs (nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare B.i0 B.J) -∗
    newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' B.Dn
      (iprop(Wt ⟨w, .open0⟩ ∗ onFs (nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare B.i0 B.J))) P W Pk md0)

/-- **The old backend's stop** (law (L2); `specRestartAtM`'s `□ (Qc0 -∗ |NC={⊤}=> Qs)`; dist/crash: `srvStopLent`). -/
def srvStopLaw (Wt : RowPh → IProp GF) : IProp GF :=
  iprop(□ ∀ w : WalPh, Wt ⟨w, .open0⟩ -∗ |NC={⊤}=> Wt ⟨w, .stopped⟩)

/-- **The recovery's mode-specific bundle at the snapshot `(j, Ds)`** (law (L3); `specRestartAtM`'s `□` law at the
WAL snapshot's pair; dist/crash: `crashK.srvRecLawK`): from the caller's resource `Kp`, the old backend's inode tag and
the stopped open's output, `bkRecParts` at the rows' share, the snapshot opens' mode `md1`, the frame (code's witness at
`⟨w, .open1 j⟩` with its half of the renamed name's claim, dist/crash's `srvOpen1Qc`) and the rename's output (the
witness at `⟨w, .renamed j⟩` with the shot). -/
def srvRecLaw (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Wt : RowPh → IProp GF) (B : SrvRowsB GF)
    (md0 : BMode HasLC.hasLC GF) (md1 : Fs.Ino → BMode HasLC.hasLC GF) (Kp : IProp GF) (j : w64) (Ds : Data) :
    IProp GF :=
  iprop(□ ∀ (w : WalPh) (γo : BNames) (P0 : BParams) (W0 Pk0 : BNames → IProp GF) (P : BParams)
      (W Pk : BNames → IProp GF),
    Kp -∗ tagIno γo.db (some B.i0) -∗
    openOutM (config.backendPathOf cfg.DataDir') γo P0 W0 Pk0 cfg.UnsafeNoFsync'
      (iprop(Wt ⟨w, .stopped⟩ ∗ onFs (nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare B.i0 B.J))) md0 -∗
    bkRecParts cfg j Ds γo (some B.i0) srvRowShare (some srvRowShare) md1
      (iprop(Wt ⟨w, .open1 j⟩ ∗ ∃ (i : Fs.Ino) (D' : Data), srvSnapShot B.γs i D' ∗
        onFs (nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare i B.J)))
      (fun is => iprop(Wt ⟨w, .renamed j⟩ ∗ srvSnapShot B.γs is Ds)) P W Pk)

/-- **The crash contract's first case over the slot's rows, the backend kept** (`bootstrapCrashContract.kept` with the
changes of the file header). -/
def bootstrapCrashContractK.kept (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) : IProp GF :=
  iprop(□ ∀ (σ : StorContents) (Hs : WalHist) (i : w64) (L : List EntryModel) (D : backend.Data)
      (M : GMap Loc MemStorNamesRec) (γd γm : GName) (c : Nat)
      -- (R10) the slot's rows: their namespace, code's witness, their outer binders, the payload, the open's certificate
      (Nk : Namespace) (Wt : RowPh → IProp GF) (B : SrvRowsB GF) (KT KP : IProp GF)
      (KB : GName → Data → Data → IProp GF) (hKB : ∀ g Dl Dn, Timeless (KB g Dl Dn))
      (IC0 : Data → IProp GF) (gic0 : GName),
    ⌜σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit ∧ walReadFacts σ ∧ γ.cl.bootLen ≤ σ.commit ∧
      (σ.b = 0 → σ.base.term' = W64 0) ∧
      γ.cl.bootLen ≤ uint.nat i ∧
      0 < γ.cl.bootLen ∧
      γ.cl.bootLen = γ.boot.length ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧
      storage.snapOpensOk ∧
      N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModel (W64 0) γ.boot L).mem.lookup f).map apply.MemberM.peerURLs =
        ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      membership.allVoters (restModel (W64 0) γ.boot L).mem ∧
      clusterVerLogOk L ∧
      (uint.nat i = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
      M = ∅ ∧
      threadBound GF ≤ backend.rdPoolN ∧
      -- (R10) the rows are at the image's WAL contents, history and backend data, their area the member's WAL
      -- directory's (`srvFilesRTA`'s `a.dir = srvWalDirOf dd`)
      B.σ = σ ∧ B.Hs = Hs ∧ B.Dn = D ∧ B.a.dir = srvWalDirOf cfg.DataDir'⌝ -∗
    (∃ (γk : KVNames) (A : List EntryModel) (u : Bool),
      ⌜γk.c0 = W64 0 ∧ imageRestAt γk γ.boot i L D ∧ imageStOk (kvModel γk A) (crevOf γk A)⌝ ∗
      mvcc.api.mvccImage D (kvModel γk A) (crevOf γk A) u) -∗
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗
    {{ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth M ∗
        -- (R10) the files lent from the slot's rows, code's witness at the start, the WAL files' code-held part, the
        -- area's share and code's half of the backend path's claim (in place of `srvFilesRTA … ∗ (∃ qp, walAreaHeld a
        -- qp)`), the cluster's positive committed terms
        srvFilesLent Nk Wt (srvRowsT id B KT KB) (srvRowsP cfg.DataDir' B KP KB) ∗
        Wt ⟨.files false, .settled⟩ ∗ walFilesH B.a ∗ (∃ qp, walAreaHeld B.a qp) ∗
        onFs (nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare B.i0 B.J) ∗
        srvTermPos γ.cl ∗
        -- (R10, (L)) the open's certificate law at the crash mode, and the kept open's file input
        bootIcLaw γ.cl (bootP (storage.openLimit cfg)) (srvBootMd0 B KB hKB IC0 gic0) ∗
        srvOpen0Law cfg Wt B (srvBootMd0 B KB hKB IC0 gic0) ∗
        srvRestartDirs cfg.DataDir' ∗
        (⌜γ.snapLoc id = some γd ∧ c ≤ uint.nat i + 1⌝ ∗
          snapDirPre (config.snapDirOf cfg.DataDir') γd (srvImageM γ.authOn γ)
            (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗
          monoNatAuthOwn γm 1 c) ∗
        threadTok }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          -- (R10, (W)+(H)) the record at the crash-mode open's tag and the rows' open WAL `h`, tied to the rows
          (∃ h : WalH GF, bootOkRK cfg γ id N dir σ Hs i L D M b (some B.i0) (hw := some h) ∗
            ⌜h.toWalA = B.a ∧ h.γ.inc = B.iw ∧ h.md = walMetaEnc id B.cid⌝) ∗
          Wt ⟨.handle, .open0⟩ ∗
          monoNatAuthOwn γm 1 c ∗
          snapDirInvH (config.snapDirOf cfg.DataDir') γd (srvImageM γ.authOn γ)
            (fun j => monoNatLbOwn γm (uint.nat j + 1))) }})

/-- **The crash contract's second case over the slot's rows, the `.snap.db` recovery** (`bootstrapCrashContract.recover`
with the changes of the file header). -/
def bootstrapCrashContractK.recover (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) : IProp GF :=
  iprop(□ ∀ (σ : StorContents) (Hs : WalHist) (i : w64) (D : backend.Data) (j : w64) (Ls : List EntryModel)
      (Ds : backend.Data) (M : GMap Loc MemStorNamesRec) (R' : IProp GF) (γd γm : GName) (c : Nat)
      -- (R10) as the first case's, with the snapshot backend's certificate and the caller's recovery resource `Kp`
      (Nk : Namespace) (Wt : RowPh → IProp GF) (B : SrvRowsB GF) (KT KP : IProp GF)
      (KB : GName → Data → Data → IProp GF) (hKB : ∀ g Dl Dn, Timeless (KB g Dl Dn))
      (IC0 : Data → IProp GF) (gic0 : GName) (IC1 : Data → IProp GF) (gic1 : GName) (Kp : IProp GF),
    ⌜uint.nat i < σ.b ∧ uint.nat j = σ.b ∧
      metaIs D (i, metaTermOf D) ∧
      walReadFacts σ ∧ γ.cl.bootLen ≤ σ.commit ∧
      γ.cl.bootLen = γ.boot.length ∧
      γ.cl.bootLen ≤ σ.b ∧
      (σ.b = 0 → σ.base.term' = W64 0) ∧
      bootCfgOk cfg ∧ cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
      storage.dbOpensOk ∧
      storage.snapOpensOk ∧
      N + 7 + bootWB ≤ backend.wbInit ∧
      (∀ f, ((restModel (W64 0) γ.boot Ls).mem.lookup f).map apply.MemberM.peerURLs =
        ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      membership.allVoters (restModel (W64 0) γ.boot Ls).mem ∧
      clusterVerLogOk Ls ∧
      (uint.nat j = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
      D ≠ ∅ ∧
      M = ∅ ∧
      threadBound GF ≤ backend.rdPoolN ∧
      -- (R10) as the first case's
      B.σ = σ ∧ B.Hs = Hs ∧ B.Dn = D ∧ B.a.dir = srvWalDirOf cfg.DataDir'⌝ -∗
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗
    (∃ (γk : KVNames) (A : List EntryModel) (u : Bool),
      ⌜γk.c0 = W64 0 ∧ imageRestAt γk γ.boot j Ls Ds ∧ imageStOk (kvModel γk A) (crevOf γk A)⌝ ∗
      mvcc.api.mvccImage Ds (kvModel γk A) (crevOf γk A) u) -∗
    (⌜j = W64 0⌝ ∨ srvCIPair γ.cl j (metaTermOf Ds)) -∗
    {{ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth M ∗
        -- (R10) as the first case's
        srvFilesLent Nk Wt (srvRowsT id B KT KB) (srvRowsP cfg.DataDir' B KP KB) ∗
        Wt ⟨.files false, .settled⟩ ∗ walFilesH B.a ∗ (∃ qp, walAreaHeld B.a qp) ∗
        onFs (nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare B.i0 B.J) ∗
        srvTermPos γ.cl ∗
        storage.snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) Ds R' ∗
        -- (R10, (L)) the opens' certificate laws, the kept open's file input, the stop law, the caller's resource and
        -- the recovery law at the WAL snapshot's pair
        bootIcLaw γ.cl (bootP (storage.openLimit cfg)) (srvBootMd0 B KB hKB IC0 gic0) ∗
        □ (∀ is : Fs.Ino, bootIcLaw γ.cl (bootP (storage.openLimit cfg)) (srvBootMd1 B KB hKB IC1 gic1 is)) ∗
        srvOpen0Law cfg Wt B (srvBootMd0 B KB hKB IC0 gic0) ∗
        srvStopLaw Wt ∗ Kp ∗
        srvRecLaw cfg Wt B (srvBootMd0 B KB hKB IC0 gic0) (srvBootMd1 B KB hKB IC1 gic1) Kp j Ds ∗
        srvRestartDirs cfg.DataDir' ∗
        (⌜γ.snapLoc id = some γd ∧ c ≤ σ.b + 1⌝ ∗
          snapDirPre (config.snapDirOf cfg.DataDir') γd (srvImageM γ.authOn γ)
            (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗
          monoNatAuthOwn γm 1 c) ∗
        threadTok }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          -- (R10, (W)+(H)) the record at the snapshot backend's tag (its renamed inode `is`) and the rows' open WAL
          (∃ (is : Fs.Ino) (h : WalH GF), bootOkRK cfg γ id N dir σ Hs j Ls Ds M b (some is) (hw := some h) ∗
            ⌜h.toWalA = B.a ∧ h.γ.inc = B.iw ∧ h.md = walMetaEnc id B.cid⌝) ∗
          Wt ⟨.handle, .open1 j⟩ ∗ R' ∗
          monoNatAuthOwn γm 1 c ∗
          snapDirInvH (config.snapDirOf cfg.DataDir') γd (srvImageM γ.authOn γ)
            (fun j => monoNatLbOwn γm (uint.nat j + 1))) }})

/-- **`bootstrap`'s contract on a data directory a crash left, over the keep slot's lent rows** (the target that
replaces `bootstrapCrashContract` once proved; the file header). -/
def bootstrapCrashContractK (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) : IProp GF :=
  iprop(bootstrapCrashContractK.kept cfg U γ id N dir ∗ bootstrapCrashContractK.recover cfg U γ id N dir)

instance bootstrapCrashContractK_persistent (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) :
    Persistent (bootstrapCrashContractK (GF := GF) cfg U γ id N dir) := by
  unfold bootstrapCrashContractK bootstrapCrashContractK.kept bootstrapCrashContractK.recover; infer_instance

end boot
