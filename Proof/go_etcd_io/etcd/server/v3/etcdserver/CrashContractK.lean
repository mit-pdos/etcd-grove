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
  `⟨.handle, .open0⟩` (resp. `⟨.handle, .open1 j⟩`); or (B4-R R15b, etcd-grove-03 #50 7458129821) in both cases the
  torn revival's outcome: at a revived pair `j'` above `σ.b` and `i`, the record at the renamed inode's tag over the
  revived data `Ds'` (its meta keys and the snapshot directory's image `srvImageM`) and the image's log `Ls'`
  (`srvRLogLb ⟨γ, [], 0⟩ Ls'` of length `j'`), with the one-shot and the tie, and the witness at `⟨.handle, .open1 j'⟩`;
  (B4-R R15c, #50 7458476581) the membership and cluster-version facts at `Ls'` come from the law `□ srvLogFactsLaw γ`,
  a premise of both cases (their own logs `L`/`Ls` keep them as pure premises).

Everything else is `bootstrapCrashContract`'s (whose docstrings say why each conjunct is there). Not yet proved: its
proof needs crash-mode cores over `specRestartAtM` and the lent WAL callees (`wal.Unsaved`, the directory probe,
`openWALFromSnapshot`/`wal.Open`, `ReadAll`, `RecordSnapshotDrop`), so `bootstrapCrashContract` keeps its proof path
(`bootstrapCrashContract_of_core`) and its users until then. Open: the revival's take in crash mode (its law needs the
taken file's image, R7's gap 3): (B4-R R15, etcd-grove-03 #50 7457857806) the fourth law `srvRevLaw` (the stop law and
the recovery law at every revived pair, premised on the torn read's image facts) in both cases, and (#50 7457331248 (b))
the open WAL's one-shot `srvHdlShot B.γhw h` in both posts. No axiom reaches this module.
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

/-- **The kept backend's crash-mode open** (`specRestartAtM`'s `md0` at the slot's rows): the old generation's payload
`KB B.γr`, the certificate `IC0` saved at `gic0`, the crashed-side token `B.γt`; (hNS H7, N4 (b1)) without the inode,
which the open's outcome names (the image's file `B.i0`, `specRestartAtM`'s `i0`). -/
def srvBootMd0 (B : SrvRowsB GF) (KB : GName → Data → Data → IProp GF) (hKB : ∀ g Dl Dn, Timeless (KB g Dl Dn))
    (IC0 : Data → Data → IProp GF) (Out0 : Data → IProp GF) (gic0 gout0 : GName) : BModeF HasLC.hasLC GF :=
  .crash (KB B.γr) IC0 Out0 gic0 gout0 B.γt rfl (fun Dl Dn => hKB B.γr Dl Dn)

/-- **The snapshot backend's crash-mode opens** (`specRestartAtM`'s `bmJ` at the slot's rows, as dist/crash's
`srvRecMode`): the new generation's payload `KB B.γr1`, the certificate `IC1` saved at `gic1`, the crashed-side token
`B.γt1`; (hNS H7, N4 (b1)) without the inode, which the open's outcome names (the renamed file). -/
def srvBootMd1 (B : SrvRowsB GF) (KB : GName → Data → Data → IProp GF) (hKB : ∀ g Dl Dn, Timeless (KB g Dl Dn))
    (IC1 : Data → Data → IProp GF) (Out1 : Data → IProp GF) (gic1 gout1 : GName) : BModeF HasLC.hasLC GF :=
  .crash (KB B.γr1) IC1 Out1 gic1 gout1 B.γt1 rfl (fun Dl Dn => hKB B.γr1 Dl Dn)

theorem srvBootMd0_tagOf (B : SrvRowsB GF) (KB : GName → Data → Data → IProp GF)
    (hKB : ∀ g Dl Dn, Timeless (KB g Dl Dn)) (IC0 : Data → Data → IProp GF) (Out0 : Data → IProp GF) (gic0 gout0 : GName)
    (i : Fs.Ino) : ((srvBootMd0 B KB hKB IC0 Out0 gic0 gout0).at i).tagOf = some i := rfl

theorem srvBootMd1_tagOf (B : SrvRowsB GF) (KB : GName → Data → Data → IProp GF)
    (hKB : ∀ g Dl Dn, Timeless (KB g Dl Dn)) (IC1 : Data → Data → IProp GF) (Out1 : Data → IProp GF) (gic1 gout1 : GName)
    (i : Fs.Ino) : ((srvBootMd1 B KB hKB IC1 Out1 gic1 gout1).at i).tagOf = some i := rfl

/-- **The kept open's file input, lent from the rows** (law (L1); `specRestartAtM`'s `Fx -∗ newFileM … md0`; dist/crash:
`srvOpen0Lent`): code's witness at `⟨w, .settled⟩` and its half of the backend path's claim give the crash-mode open's
file input over the rows' data `B.Dn`, whose commit leaves the witness at `⟨w, .open0⟩` with code's half. (hNS H7, N4
(b1)) The commit leaves the witness with a quarter of the claim (dist/crash's `srvCodeQc`), and the open's closing wand
code's half, at the outcome's inode `B.i0` (`specRestartAtM`'s file input at `i0 := B.i0`). -/
def srvOpen0Law (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Wt : RowPh → IProp GF) (B : SrvRowsB GF)
    (md0 : BModeF HasLC.hasLC GF) : IProp GF :=
  iprop(□ ∀ (w : WalPh) (P : BParams) (W Pk : BNames → IProp GF),
    Wt ⟨w, .settled⟩ -∗ onFs (nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare B.i0 B.J) -∗
    newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' B.Dn
      (fun _ => iprop(Wt ⟨w, .open0⟩ ∗
        onFs iprop(∃ hh : Fs.NamesH, Fs.osNames B.J (.only [go!"db"]) (DFrac.own Qp.quarter) hh)))
      (fun x => iprop(⌜x.2 = B.i0⌝ ∗ Wt ⟨w, .open0⟩ ∗
        onFs (nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare B.i0 B.J))) P W Pk md0)

/-- **The old backend's stop** (law (L2); `specRestartAtM`'s `□ (Qc0 -∗ |NC={⊤}=> Qs)`; dist/crash: `srvStopLent`). -/
def srvStopLaw (Wt : RowPh → IProp GF) : IProp GF :=
  iprop(□ ∀ w : WalPh, Wt ⟨w, .open0⟩ -∗ |NC={⊤}=> Wt ⟨w, .stopped⟩)

/-- **The recovery's mode-specific bundle at the snapshot `(j, Ds)`** (law (L3); `specRestartAtM`'s `□` law at the
WAL snapshot's pair; dist/crash: `crashK.srvRecLawK`): from the caller's resource `Kp`, the old backend's inode tag and
the stopped open's output, `bkRecParts` at the rows' share, the snapshot opens' mode `md1`, the frame (code's witness at
`⟨w, .open1 j⟩` with its half of the renamed name's claim, dist/crash's `srvOpen1Qc`) and the rename's output (the
witness at `⟨w, .renamed j⟩` with the shot). -/
def srvRecLaw (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Wt : RowPh → IProp GF) (B : SrvRowsB GF)
    (md0 : BModeF HasLC.hasLC GF) (md1 : BModeF HasLC.hasLC GF) (Kp : IProp GF) (j : w64) (Ds : Data) :
    IProp GF :=
  iprop(□ ∀ (w : WalPh) (γo : BNames) (P0 : BParams) (W0 Pk0 : BNames → IProp GF) (P : BParams)
      (W Pk : BNames → IProp GF),
    Kp -∗ tagIno γo.db (some B.i0) -∗
    openOutM (config.backendPathOf cfg.DataDir') γo P0 W0 Pk0 cfg.UnsafeNoFsync'
      (fun _ => iprop(Wt ⟨w, .stopped⟩ ∗ onFs (nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare B.i0 B.J)))
      B.i0 md0 -∗
    bkRecParts cfg j Ds γo (some B.i0) srvRowShare (some srvRowShare) (fun _ => md1)
      (fun _ => iprop(Wt ⟨w, .open1 j⟩ ∗
        onFs iprop(∃ hh : Fs.NamesH, Fs.osNames B.J (.only [go!"db"]) (DFrac.own Qp.quarter) hh)))
      (fun _ => iprop(Wt ⟨w, .open1 j⟩ ∗ ∃ (i : Fs.Ino) (D' : Data), srvSnapShot B.γs i D' ∗
        onFs (nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare i B.J)))
      (fun is => iprop(Wt ⟨w, .renamed j⟩ ∗ srvSnapShot B.γs is Ds)) P W Pk)

/-- **The torn revival's law** (law (L4), B4-R R15, ledger "`bootstrapCrashContractK`: the handle's one-shot …";
etcd-grove-03 #50 7457857806): the stop law, and the recovery law `srvRecLaw` at every pair `(j', Ds')` the revival can
open. On torn files `ValidSnapshotEntries` may return a newest pair `s` above the files' base index
(`wal.ValidSnapshotEntries.specFilesAt`'s torn arm), and `bootstrapBackend` then takes the `.snap.db` of index `s.1`
(`specRestartAtM`'s take), stops the old backend and needs the recovery's bundle at `(s.1, Dj)`. The premises are
exactly the facts that path gives for the revived pair `(j', Ds')`:
* `σ.b < uint.nat j'`: the torn arm's `uint.Z σ.base.index' < uint.Z s.1` (also the take's second premise);
* `uint.nat i < uint.nat j'`: the take's first premise `uint.Z m0.1 < uint.Z j` at the kept open's stored pair
  `m0 = (i, metaTermOf D)` (a pair at or below it, the torn arm's other disjunct, is not revived);
* `metaIs Ds' (j', metaTermOf Ds')`: the take's meta keys of the revived data;
* `srvImageM γ j' Ds'`: the member's snapshot directory's image at `j'` (`snapDir_take`'s, through the
  contract's `snapDirPre … (srvImageM γ)` and the token `snapSaved γd j'`; it holds the pair's commit,
  `srvCIPair`).
dist/crash discharges it with `srvStopLent` and `crashK.srvRecLawK` (the image as `bkImgAny`, `metaIdxOf Ds' = j'`,
`metaIdxOf B.Dn < j'`). -/
def srvRevLaw (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (Wt : RowPh → IProp GF)
    (B : SrvRowsB GF) (md0 : BModeF HasLC.hasLC GF) (md1 : BModeF HasLC.hasLC GF) (Kp : IProp GF)
    (σ : StorContents) (i : w64) : IProp GF :=
  iprop(srvStopLaw Wt ∗
    □ ∀ (j' : w64) (Ds' : Data),
      ⌜σ.b < uint.nat j' ∧ uint.nat i < uint.nat j' ∧ metaIs Ds' (j', metaTermOf Ds')⌝ -∗
      srvImageM γ j' Ds' -∗
      srvRecLaw cfg Wt B md0 md1 Kp j' Ds')

/-- **The log facts law** (B4-R R15c, etcd-grove-03 #50 7458476581): every committed log the server's raft holds from
the start (`srvRLogLb ⟨γ, [], W64 0⟩ L'`) has its members' peer URLs those of `memBoot γ.boot`, all its members voters,
and passes `Recover`'s cluster-version check. The cases take it (under `□`) for the posts' torn-revival arm, whose
revived log `Ls'` is bound there with only that lower bound; each case keeps the three facts as pure premises on its
own log (`L`, `Ls`), for which it holds no `srvRLogLb`. Its first argument is the form the revival arm binds
(`dbImage`'s `⟨γ, [], 0⟩`), the `ServerRaftNames` `restart_clusterVerLogOk` takes (with `pre = []`, so its
`clusterVerLogOk ([] ++ L')` is this law's `clusterVerLogOk L'`), at its mask `⊤`. dist/crash discharges it
(`MemberCrashBoot`) from the stopped incarnation's `kvInvOff`, `srvRaftLogInv`: `restart_clusterVerLogOk`, and the vote
facts as `ApplyAllSnapLemmas`'s `hvotI`. -/
def srvLogFactsLaw (γ : SrvRaft) : IProp GF :=
  iprop(∀ L' : List EntryModel, srvRLogLb ⟨γ, [], W64 0⟩ L' ={⊤}=∗
    ⌜(∀ f, ((restModel (W64 0) γ.boot L').mem.lookup f).map apply.MemberM.peerURLs =
        ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
      membership.allVoters (restModel (W64 0) γ.boot L').mem ∧
      clusterVerLogOk L'⌝)

/-- **The crash contract's first case over the slot's rows, the backend kept** (`bootstrapCrashContract.kept` with the
changes of the file header). -/
def bootstrapCrashContractK.kept (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) : IProp GF :=
  iprop(□ ∀ (σ : StorContents) (Hs : WalHist) (i : w64) (L : List EntryModel) (D : backend.Data)
      (M : GMap Loc MemStorNamesRec) (γd γm : GName) (c : Nat)
      -- (R10) the slot's rows: their namespace, code's witness, their outer binders, the payload, the open's certificate
      (Nk : Namespace) (Wt : RowPh → IProp GF) (B : SrvRowsB GF) (KT KP : IProp GF)
      (KB : GName → Data → Data → IProp GF) (hKB : ∀ g Dl Dn, Timeless (KB g Dl Dn))
      (IC0 : Data → Data → IProp GF) (Out0 : Data → IProp GF) (gic0 gout0 : GName) (IC1 : Data → Data → IProp GF) (Out1 : Data → IProp GF) (gic1 gout1 : GName) (Kp : IProp GF),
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
      (clusterVerLogOk L ∧
        -- (F12, 2026-12-10, #84 7579604207) the rest model's buckets at the log an image of its members
        membership.clusterImageOk (restModel (W64 0) γ.boot L).bk (restModel (W64 0) γ.boot L).mem) ∧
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
    -- (keepfix (c) step 2, T5/T6) the files' hard state's term certifies its commit, the raft-term key its index
    (⌜σ.hs.Commit' = W64 0⌝ ∨ □ srvRtCert γ.cl σ.hs.Commit' σ.hs.Term') -∗ rkCert γ.cl (metaRaftTermOf D) -∗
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
        -- (R10, (L)) the open's certificate law at the crash mode, and the kept open's file input; (R15, (L4)) the
        -- revived snapshot's opens' certificate law, the caller's recovery resource and the torn revival's law;
        -- (R15c) the log facts law, for the revived log
        □ (∀ i : Fs.Ino, bootIcLaw γ.cl (bootP (storage.openLimit cfg)) ((srvBootMd0 B KB hKB IC0 Out0 gic0 gout0).at i)) ∗
        □ srvLogFactsLaw γ ∗
        srvOpen0Law cfg Wt B (srvBootMd0 B KB hKB IC0 Out0 gic0 gout0) ∗
        □ (∀ i : Fs.Ino, bootIcLaw γ.cl (bootP (storage.openLimit cfg)) ((srvBootMd1 B KB hKB IC1 Out1 gic1 gout1).at i)) ∗ Kp ∗
        □ srvRevLaw cfg γ Wt B (srvBootMd0 B KB hKB IC0 Out0 gic0 gout0) (srvBootMd1 B KB hKB IC1 Out1 gic1 gout1) Kp σ i ∗
        srvRestartDirs cfg.DataDir' ∗
        (⌜γ.snapLoc id = some γd ∧ c ≤ uint.nat i + 1⌝ ∗
          snapDirPre (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
            (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗
          monoNatAuthOwn γm 1 c) ∗
        threadTok }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          -- (R10, (W)+(H)) the record at the crash-mode open's tag and the rows' open WAL `h`, tied to the rows
          -- (R15) and to the rows' handle by its one-shot (`srvHdlShot_agree`)
          ((∃ h : WalH GF, bootOkRK cfg γ id N dir σ Hs i L D M b (some B.i0) (hw := some h) ∗
            srvHdlShot B.γhw h ∗ ⌜h.toWalA = B.a ∧ h.γ.inc = B.iw ∧ h.md = walMetaEnc id B.cid⌝ ∗
            Wt ⟨.handle, .open0⟩) ∨
          -- (R15b, etcd-grove-03 #50 7458129821) or the torn revival (`srvRevLaw`): the kept backend stopped and the
          -- `.snap.db` of a revived pair `(j', Ds')` recovered, code's witness at `.open1 j'`; `Ds'` the take's data
          -- with the directory's image, `Ls'` the image's log (`dbImage`'s `A`)
          (∃ (j' : w64) (is : Fs.Ino) (Ls' : List EntryModel) (Ds' : Data) (h : WalH GF),
            ⌜σ.b < uint.nat j' ∧ uint.nat i < uint.nat j' ∧ metaIs Ds' (j', metaTermOf Ds') ∧
              uint.nat j' = Ls'.length⌝ ∗
            srvImageM γ j' Ds' ∗ srvRLogLb ⟨γ, [], W64 0⟩ Ls' ∗
            bootOkRK cfg γ id N dir σ Hs j' Ls' Ds' M b (some is) (hw := some h) ∗
            srvHdlShot B.γhw h ∗ ⌜h.toWalA = B.a ∧ h.γ.inc = B.iw ∧ h.md = walMetaEnc id B.cid⌝ ∗
            Wt ⟨.handle, .open1 j'⟩)) ∗
          monoNatAuthOwn γm 1 c ∗
          snapDirInvH (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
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
      (IC0 : Data → Data → IProp GF) (Out0 : Data → IProp GF) (gic0 gout0 : GName) (IC1 : Data → Data → IProp GF) (Out1 : Data → IProp GF) (gic1 gout1 : GName) (Kp : IProp GF),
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
      (clusterVerLogOk Ls ∧
        -- (F12, 2026-12-10, #84 7579604207) the rest model's buckets at the log an image of its members
        membership.clusterImageOk (restModel (W64 0) γ.boot Ls).bk (restModel (W64 0) γ.boot Ls).mem) ∧
      (uint.nat j = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
      D ≠ ∅ ∧
      M = ∅ ∧
      threadBound GF ≤ backend.rdPoolN ∧
      -- (R10) as the first case's
      B.σ = σ ∧ B.Hs = Hs ∧ B.Dn = D ∧ B.a.dir = srvWalDirOf cfg.DataDir'⌝ -∗
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗
    -- (keepfix (c) step 2, T5/T6) the files' hard state's term certifies its commit, the raft-term key its index
    (⌜σ.hs.Commit' = W64 0⌝ ∨ □ srvRtCert γ.cl σ.hs.Commit' σ.hs.Term') -∗ rkCert γ.cl (metaRaftTermOf D) -∗
    (∃ (γk : KVNames) (A : List EntryModel) (u : Bool),
      ⌜γk.c0 = W64 0 ∧ imageRestAt γk γ.boot j Ls Ds ∧ imageStOk (kvModel γk A) (crevOf γk A)⌝ ∗
      mvcc.api.mvccImage Ds (kvModel γk A) (crevOf γk A) u) -∗
    (⌜j = W64 0⌝ ∨ srvCIPair γ.cl j (metaTermOf Ds)) -∗
    -- (keepfix (c) step 2, amendment 3) and its raft-term key certified (its image certificate's row)
    rkCert γ.cl (metaRaftTermOf Ds) -∗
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
        -- the recovery law at the WAL snapshot's pair; (R15c) the log facts law, for the revived log
        □ (∀ i : Fs.Ino, bootIcLaw γ.cl (bootP (storage.openLimit cfg)) ((srvBootMd0 B KB hKB IC0 Out0 gic0 gout0).at i)) ∗
        □ srvLogFactsLaw γ ∗
        □ (∀ i : Fs.Ino, bootIcLaw γ.cl (bootP (storage.openLimit cfg)) ((srvBootMd1 B KB hKB IC1 Out1 gic1 gout1).at i)) ∗
        srvOpen0Law cfg Wt B (srvBootMd0 B KB hKB IC0 Out0 gic0 gout0) ∗
        srvStopLaw Wt ∗ Kp ∗
        srvRecLaw cfg Wt B (srvBootMd0 B KB hKB IC0 Out0 gic0 gout0) (srvBootMd1 B KB hKB IC1 Out1 gic1 gout1) Kp j Ds ∗
        -- (R15, (L4)) the torn revival's law
        □ srvRevLaw cfg γ Wt B (srvBootMd0 B KB hKB IC0 Out0 gic0 gout0) (srvBootMd1 B KB hKB IC1 Out1 gic1 gout1) Kp σ i ∗
        srvRestartDirs cfg.DataDir' ∗
        (⌜γ.snapLoc id = some γd ∧ c ≤ σ.b + 1⌝ ∗
          snapDirPre (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
            (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗
          monoNatAuthOwn γm 1 c) ∗
        threadTok }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          -- (R10, (W)+(H)) the record at the snapshot backend's tag (its renamed inode `is`) and the rows' open WAL
          -- (R15) tied to the rows' handle by its one-shot (`srvHdlShot_agree`)
          ((∃ (is : Fs.Ino) (h : WalH GF), bootOkRK cfg γ id N dir σ Hs j Ls Ds M b (some is) (hw := some h) ∗
            srvHdlShot B.γhw h ∗ ⌜h.toWalA = B.a ∧ h.γ.inc = B.iw ∧ h.md = walMetaEnc id B.cid⌝ ∗
            Wt ⟨.handle, .open1 j⟩ ∗ R') ∨
          -- (R15b, etcd-grove-03 #50 7458129821) or the torn revival (`srvRevLaw`): the kept backend stopped and the
          -- `.snap.db` of a revived pair `(j', Ds')` recovered in place of the WAL snapshot's `(j, Ds)`, code's witness
          -- at `.open1 j'`; `Ds'`, `Ls'` as in the first case; `R'` not returned (`specRestartAtM`'s torn arm returns
          -- neither it nor the snapshot's `snapHeld`)
          (∃ (j' : w64) (is : Fs.Ino) (Ls' : List EntryModel) (Ds' : Data) (h : WalH GF),
            ⌜σ.b < uint.nat j' ∧ uint.nat i < uint.nat j' ∧ metaIs Ds' (j', metaTermOf Ds') ∧
              uint.nat j' = Ls'.length⌝ ∗
            srvImageM γ j' Ds' ∗ srvRLogLb ⟨γ, [], W64 0⟩ Ls' ∗
            bootOkRK cfg γ id N dir σ Hs j' Ls' Ds' M b (some is) (hw := some h) ∗
            srvHdlShot B.γhw h ∗ ⌜h.toWalA = B.a ∧ h.γ.inc = B.iw ∧ h.md = walMetaEnc id B.cid⌝ ∗
            Wt ⟨.handle, .open1 j'⟩)) ∗
          monoNatAuthOwn γm 1 c ∗
          snapDirInvH (config.snapDirOf cfg.DataDir') γd (srvImageM γ)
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
