/-
(hraft_robust R6) **The restartable server machine's generations** (`rserver.serverR`, every server's machine): what a
generation of server `j` starts from (`rsrvPc K j L`, the crash-surviving state between generations) and, while it
runs, its per-generation invariant (`rgInv`), which the generation's main goroutine moves through its phases and the
crash wand (`CrashBootWpT`'s) opens.

**Between generations** (`rsrvPc`): the server's persistent share (`srvShareP`: `srvShare` but its token), the
generation's file-system resources (kvraft's `kvGenAt`, for three durable files of the data directory: `dir/raft`,
`dir/snap`, `dir/n0`, each with its two names' claim and what the generation found there, `durFound`/
`durFoundTmp`), and the durable phase (`rsrvDur`), read off the marker `dir/n0`'s contents `vn`:
* **unmarked** (no first start completed): the share's token, or (claimed) the server's package of the drawn
  protocol `n` (`srvPkg`, the model at its genesis state, untouched: raft never ran);
* **marked `n`**: the drawn size `n`, the package's persistent part (`srvPkgP`), and the server's dead crash state
  (`deadCoreH … X svs`: `deadCore` without the latest's slice, heap-free, `DeadH.lean`; raft's `raft_crash`/`dead_fire` or the genesis bundle) with the files' images tied to `X`
  (`rstOk`: `dir/raft` decodes to `X`'s stores, `dir/snap` holds its latest snapshot).

**A generation** (`RG`: its names; `rgInv`): booted before its WP (the three files' `durable` boots, raft's crash-state
names `DurNames` and the generation's own ghost names, then `rgInv` allocated at the phase `pre`), its phases (`RPh`,
½ main, ½ `rgInv`):
* `pre`: the stores are not booted; `rgInv` holds `dir/raft`'s and `dir/snap`'s `durSt` and the durable phase;
* `unm` (first start): `readN0` found no marker (its commit moved `pre` to `unm`, or, on a marker, to `rstd`);
* `fresh n g gs` (first start): the stores booted (`disk_boot_fresh`, `snap_boot_fresh`), the package claimed;
* `mark n g gs` (first start): the bootstrap done, the marker's rename done (synced or not): the client views at the
  bootstrapped image, the package (still at genesis);
* `rstd n g v` (restart): the disk booted at `dir/raft`'s image (`disk_boot_img`, at `readN0`'s commit), the views and
  the dead crash state;
  `dir/snap`'s `durSt` still here, at its contents `v` (pinned in the phase: `OpenSnaps` reads it and boots it at
  two atomic updates);
* `marked n g gs` (first start): `mark` with the marker synced (`durable.Write`'s second update);
* `rst n g gs` (restart): the stores booted at the files' images, the views, the dead crash state;
* `armed n g gs alb`: raft armed (`raft_arm_at`): its crash invariant and crash token.
Each phase is its live resources or its crashed side (`rgCr`: `crashed` and the crash wand's token, deposited when
the wand has run); the `durSt`s of the files a phase has not booted yet (and the marker's) stay outside that
disjunct, since the atomic updates of `durable` and of `OpenSnaps` carry no `notCrashed`: in the crashed case the
main goroutine still hands them over (and refutes `crashed` at its next step, `wp_ncfupd`). Every phase but `pre` banks the later credits its crash needs (the crash wand's one credit opens `rgInv`; each store
invariant and raft's need one more). The stores' window families are fixed at their boot (`rgWl`, `rgWs`, `rgQc`,
`token` for `Wf`): raft's (`logWin`, `stWin`, `snapWin`) once armed (`armedP`, persistent), the bootstrap's lend
(`bootLend`) before; `rg.γb : dghostVar Nat` is `0` during the bootstrap, `1` after it, `2` once armed.
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.core.Crash
public import Hraft.Proof.github_com.hashicorp.raft.NewRaftRec
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.ServerShare
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.disk.SnapInv
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.rserver.DeadH
public import Hraft.Proof.github_com.mit_pdos.etcd_grove.examples.lib.durable.Boot

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.hraftnet.rserver

open github_com.hashicorp.raft github_com.hashicorp.raft.gprot github_com.hashicorp.raft.proto
open github_com.hashicorp.raft.examples.hraftnet github_com.hashicorp.raft.examples.hraftnet.disk
open EtcdGrove github_com.hashicorp.raft.examples.hraftnet.service

/-! ## The data directory's files -/

/-- The data directory (`rserver.DataDir`; `hraftDataDir` of the statement). -/
abbrev rDir : GoString := go!"/var/lib/hraft"

/-- `dir/raft`, the log and stable store's file, in the data directory of inode `J`. -/
def fRaft (J : Fs.Ino) : DurFs.DFile := ⟨rDir, J, go!"raft"⟩
/-- `dir/snap`, the snapshot store's file. -/
def fSnap (J : Fs.Ino) : DurFs.DFile := ⟨rDir, J, go!"snap"⟩
/-- `dir/n0`, the marker of a completed first start (`n0File`). -/
def fN0 (J : Fs.Ino) : DurFs.DFile := ⟨rDir, J, go!"n0"⟩

/-- The marker's size, if the contents are a valid marker for `ns` servers (`readN0(dir, ns)`: one byte,
`1..ns`). -/
def n0Of (ns : Nat) : Option GoString → Option Nat
  | some [b] => if 1 ≤ uint.nat b ∧ uint.nat b ≤ ns then some (uint.nat b) else none
  | _ => none

/-- No valid marker in the marker's durable state, nor in what a crash may keep of it. -/
def unmarked (ns : Nat) (s : DurFs.DurSt) : Prop :=
  n0Of ns s.cur = none ∧ ∀ v, s.alt = some v → n0Of ns v = none

/-- The marker of size `n` is durable. -/
def markedAt (ns : Nat) (s : DurFs.DurSt) (n : Nat) : Prop := n0Of ns s.cur = some n ∧ s.alt = none

/-- The marker's rename of size `n` is done (synced or not: a crash keeps it, or the unmarked contents before). -/
def marking (ns : Nat) (s : DurFs.DurSt) (n : Nat) : Prop :=
  n0Of ns s.cur = some n ∧ ∀ v, s.alt = some v → n0Of ns v = none

/-! ## The phases -/

/-- A generation's phase (see the file header). -/
inductive RPh where
  | pre
  | unm
  | fresh (n : Nat) (g : DiskGen) (gs : SnapGen)
  | mark (n : Nat) (g : DiskGen) (gs : SnapGen)
  | marked (n : Nat) (g : DiskGen) (gs : SnapGen)
  | rstd (n : Nat) (g : DiskGen) (v : Option GoString)
  | rst (n : Nat) (g : DiskGen) (gs : SnapGen)
  | armed (n : Nat) (g : DiskGen) (gs : SnapGen) (alb : GName)

instance durGS_countable : Pos.Countable DurFs.DurGS :=
  Pos.Countable.ofInjective (fun d => Pos.Countable.encode (d.γs, d.γp, d.γc))
    (fun a b h => by
      have h := Pos.encode_inj h
      cases a; cases b; simp only [Prod.mk.injEq] at h; simp_all)

instance dfile_countable : Pos.Countable DurFs.DFile :=
  Pos.Countable.ofInjective (fun f => Pos.Countable.encode (f.d, f.J, f.b))
    (fun a b h => by
      have h := Pos.encode_inj h
      cases a; cases b; simp only [Prod.mk.injEq] at h; simp_all)

instance diskGen_countable : Pos.Countable DiskGen :=
  Pos.Countable.ofInjective (fun g => Pos.Countable.encode (g.γd, g.f, g.R, g.γl, g.γs, g.γw, g.γk))
    (fun a b h => by
      have h := Pos.encode_inj h
      cases a; cases b; simp only [Prod.mk.injEq] at h; simp_all)

instance snapGen_countable : Pos.Countable SnapGen :=
  Pos.Countable.ofInjective (fun g => Pos.Countable.encode (g.γd, g.f, g.R, g.γl, g.γw, g.γk))
    (fun a b h => by
      have h := Pos.encode_inj h
      cases a; cases b; simp only [Prod.mk.injEq] at h; simp_all)

def rphEnc : RPh → Nat × Option (Nat × DiskGen × Option SnapGen × GName) × Option (Option GoString)
  | .pre => (5, none, none)
  | .unm => (6, none, none)
  | .rstd n g v => (4, some (n, g, none, 0), some v)
  | .fresh n g gs => (0, some (n, g, some gs, 0), none)
  | .mark n g gs => (1, some (n, g, some gs, 0), none)
  | .marked n g gs => (7, some (n, g, some gs, 0), none)
  | .rst n g gs => (2, some (n, g, some gs, 0), none)
  | .armed n g gs alb => (3, some (n, g, some gs, alb), none)

theorem rphEnc_inj (a b : RPh) (h : rphEnc a = rphEnc b) : a = b := by
  cases a <;> cases b <;> simp only [rphEnc, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    simp_all

instance rph_countable : Pos.Countable RPh :=
  Pos.Countable.ofInjective (fun p => Pos.Countable.encode (rphEnc p))
    (fun a b h => rphEnc_inj a b (Pos.encode_inj h))

/-- A placeholder `RNames` (unused before `NewRaft`, which allocates the generation's). -/
def rnames0 : RNames := Classical.choice ⟨by constructor <;> repeat' (first | exact 0 | constructor)⟩

/-- **A generation's names** (see the file header). -/
structure RG where
  R : Fs.Roots
  J : Fs.Ino
  dr : DurFs.DurGS
  ds : DurFs.DurGS
  dn0 : DurFs.DurGS
  dn : DurNames
  γb : GName
  γF : GName
  γFs : GName
  γph : GName
  γk : GName

/-- The generation's invariant's namespace (inside `durable`'s atomic updates' mask, outside the stores'). -/
def rgN : Namespace := nroot .@ "hraftrgen"

/-! ## Definitions over the deployment's names -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk]
  [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS] [package_sem : github_com.hashicorp.raft.Assumptions]
variable [disk_sem : github_com.hashicorp.raft.examples.hraftnet.disk.Assumptions]

/-- Server `j`'s raft id. -/
abbrev sidJ (j : Nat) : SID := sidOf (W64 (j : Int))

/-- **Server `j`'s share, but its token** (persistent; every generation's). -/
def srvShareP (K : HCluster GF) (j : Nat) : IProp GF :=
  iprop(confProtos K.γc K.D ∗ ([∗list] a ∈ K.D.srvA, net.rpc.rpcAddr (Gg := hG.goose_globalGS) K.W a) ∗
    net.rpc.rpcLisP (Gg := hG.goose_globalGS) K.W (K.D.srvA.getD (j - 1) go!"") [] [] ∗
    ⌜clusterSS K ∧ γsOk K⌝ ∗ drawInv K)

instance srvShareP_persistent K j : Persistent (srvShareP (GF := GF) K j) := by
  unfold srvShareP; infer_instance

/-- **The persistent part of server `j`'s package of the protocol `n`.** -/
def srvPkgP (K : HCluster GF) (n j : Nat) : IProp GF :=
  iprop(Inv (K.γs n) ∗ isSrv (K.γs n) (sidJ j) ∗ frInv (K.γs n) (K.fcs n) ∗ linStep (K.γs n) (K.fcs n) ∗
    inv (nroot .@ "hraftimg") iprop(∃ m : Img, imgQ (K.γs n) (sidJ j) m))

instance srvPkgP_persistent K n j : Persistent (srvPkgP (GF := GF) K n j) := by
  unfold srvPkgP; infer_instance

/-- **Unmarked**: the share's token, or the claimed package of the drawn protocol (at its genesis state). -/
def rsrvU (K : HCluster GF) (j : Nat) : IProp GF :=
  iprop(shareTok K j ∨ ∃ n : Nat, ⌜N0Ok K.D.ns n⌝ ∗ chosen K.γc n ∗ srvPkg K n j)

/-- **The files' images hold the dead crash state `X`** (pure): `dir/raft` decodes to `X`'s stores (`staged` is
volatile), `dir/snap` holds its latest snapshot (with its servers `svs`). (R6: the restart's further facts on `X`,
for `RecOk` after `dead_vacant`, are added here as the crash lemmas need them.) -/
def rstOk (vr vs : Option GoString) (X : SrvDur) (svs : List github_com.hashicorp.raft.Server) : Prop :=
  (∃ I : DiskImg, I.Ok ∧ vr = some (encImg I) ∧ (I.absL (W64 0)).m = X.A.m ∧ (I.absL (W64 0)).ci = X.A.ci ∧
    I.absS = X.D) ∧ snapHolds vs X.lat svs

/-- **Marked `n`**: the drawn size, the package's persistent part, the dead crash state at the files' images. -/
def rsrvM (K : HCluster GF) (j n : Nat) (vr vs : Option GoString) : IProp GF :=
  iprop(⌜N0Ok K.D.ns n⌝ ∗ chosen K.γc n ∗ srvPkgP K n j ∗
    ∃ (rc : RCtx GF) (X : SrvDur) (svs : List github_com.hashicorp.raft.Server),
      deadCoreH (K.γs n) (sidJ j) rc X svs ∗
      ⌜rc.snapP = snapP (K.γs n) (K.fcs n) ∧ rstOk vr vs X svs⌝)

/-- **The durable phase between generations** (see the file header), at the files' contents. -/
def rsrvDur (K : HCluster GF) (j : Nat) (vr vs vn : Option GoString) : IProp GF :=
  iprop((⌜n0Of K.D.ns vn = none⌝ ∗ rsrvU K j) ∨ (∃ n : Nat, ⌜n0Of K.D.ns vn = some n⌝ ∗ rsrvM K j n vr vs))

/-- **A durable file's generation resources** at the first tree `V`: the claim on its two names and what the
generation found there. -/
def fileGen (f : DurFs.DFile) (V : Fs.Hist) (v : Option GoString) : IProp GF :=
  iprop(Fs.osNames f.J (.only [f.b, f.tb]) (DFrac.own 1) (Fs.namesOf V f.J (.only [f.b, f.tb])) ∗
    DurFs.durFound (L := hG.goose_localGS) f V.now v ∗ DurFs.durFoundTmp (L := hG.goose_localGS) f V.now)

/-- **Server `j`'s generation before its boot** (`rsrvPc`'s body at the heap `hG`). -/
def rsrvGen (K : HCluster GF) (j : Nat) : IProp GF :=
  iprop(srvShareP K j ∗
    ∃ (R : Fs.Roots) (J : Fs.Ino) (V : Fs.Hist) (vr vs vn : Option GoString),
      ⌜V.2 = [] ∧ Fs.RootsOk R ∧ (rDir, J) ∈ R⌝ ∗ Fs.osInv ∗ Fs.osSharedInv R ∗
      Fs.osCallPerm (Fs.callKey R rDir) (1 : Qp).half ∗
      fileGen (fRaft J) V vr ∗ fileGen (fSnap J) V vs ∗ fileGen (fN0 J) V vn ∗ rsrvDur K j vr vs vn)

/-! ### The running generation -/

/-- The raft context of an armed generation: the stores' views of the generation's stores, the drawn protocol's
snapshot meaning, the FSM's names, raft's crash-state names. (`names` unused before `NewRaft`.) -/
def rcOf (K : HCluster GF) (n : Nat) (g : DiskGen) (gs : SnapGen) (alb : GName) (dn : DurNames) : RCtx GF :=
  ⟨diskOwnL g, snapsOwn gs, snapP (K.γs n) (K.fcs n), diskOwnS g, service.fsmOwn alb,
    service.respP (K.γs n) (K.fcs n) alb, rnames0, dn, true, false, RaftHooks.trivial⟩

/-- The raft context the stores' window families name (only its `dur`, `snapP` and `fx` matter to them). -/
def rcW (K : HCluster GF) (n : Nat) (dn : DurNames) : RCtx GF :=
  ⟨fun _ => iprop(True), fun _ => iprop(True), snapP (K.γs n) (K.fcs n), fun _ => iprop(True),
    fun _ => iprop(True), fun _ _ => iprop(True),
    rnames0, dn, true, false, RaftHooks.trivial⟩

/-- Raft is armed in this generation (persistent). -/
def armedP (rg : RG) : IProp GF := dghostVar rg.γb DFrac.discard (2 : Nat)

/-- The bootstrap's lend (a quarter of the boot phase's `0`: `BootstrapCluster` takes one for each store's window
and returns the windows as the families, possibly raft's side; the main goroutine's kept half refutes it). -/
def bootLend (rg : RG) : IProp GF := dghostVar rg.γb (DFrac.own (1 : Qp).half.half) (0 : Nat)

/-- **The log store's window family** of the generation: raft's once armed, or the bootstrap's lend. -/
def rgWl (K : HCluster GF) (j n : Nat) (rg : RG) (op : LogOp) : IProp GF :=
  iprop((armedP rg ∗ logWin (K.γs n) (rcW K n rg.dn) (sidJ j) op) ∨ bootLend rg)

/-- **The stable store's window family** of the generation. -/
def rgWs (K : HCluster GF) (j n : Nat) (rg : RG) (op : StableOp) : IProp GF :=
  iprop((armedP rg ∗ stWin (K.γs n) (rcW K n rg.dn) (sidJ j) op) ∨ bootLend rg)

/-- **The snapshot store's close obligation** of the generation: raft's, once armed. -/
def rgQc (K : HCluster GF) (j n : Nat) (rg : RG) (m : SnapshotMeta) (b : List w8) : IProp GF :=
  iprop(armedP rg ∗ snapWin (K.γs n) (rcW K n rg.dn) (sidJ j) m b)

/-- The disk's invariant of the generation (`Wf`: the token `γF`). -/
def rgDisk (K : HCluster GF) (j n : Nat) (rg : RG) (g : DiskGen) : IProp GF :=
  iprop(⌜g.γd = rg.dr ∧ g.f = fRaft rg.J ∧ g.R = rg.R⌝ ∗
    diskInv g (rgWl K j n rg) (rgWs K j n rg) (token rg.γF) ∗ token g.γk)

/-- The snapshot store's invariant of the generation (`Wf`: the token `γFs`). -/
def rgSnaps (K : HCluster GF) (j n : Nat) (rg : RG) (gs : SnapGen) : IProp GF :=
  iprop(⌜gs.γd = rg.ds ∧ gs.f = fSnap rg.J ∧ gs.R = rg.R⌝ ∗
    snapsInv gs (rgQc K j n rg) (token rg.γFs) ∗ token gs.γk)

/-- **The bootstrapped stable store** (`Server.lean`'s): the term `1` iff a bootstrap voter, no vote. -/
def bootSst (K : HCluster GF) (n j : Nat) (sst : StableAbs) : Prop :=
  sst.ints.lookup (go!"CurrentTerm" : List w8) =
      (if sidJ j ∈ (K.γs n).cv (K.γs n).g.data then some (W64 1) else none) ∧
    sst.ints.lookup (go!"LastVoteTerm" : List w8) = none

/-- **The crashed side of a phase** (the crash wand's token deposited: its run is done). -/
def rgCr (rg : RG) : IProp GF := iprop(crashed (hC := hG.goose_localGS.goose_crashGS) ∗ token rg.γk)

/-- **A phase's resources in `rgInv`** (see the file header), at the marker's durable state `sn`: the store files'
`durSt`s the phase still holds (outside the crash disjunct: the atomic updates of `durable` and `OpenSnaps`, which
carry no `notCrashed`, take them in either case, and the crash wand's `durInv_crash` gives them back), and the
phase's live resources, or its crashed side (`rgCr`). -/
def phRes (K : HCluster GF) (j : Nat) (rg : RG) (sn : DurFs.DurSt) : RPh → IProp GF
  | .pre => iprop(∃ sr ss : DurFs.DurSt, DurFs.durSt rg.dr sr ∗ DurFs.durSt rg.ds ss ∗ ⌜sr.alt = none ∧ ss.alt = none⌝ ∗
      (((⌜unmarked K.D.ns sn⌝ ∗ rsrvU K j) ∨ (∃ n : Nat, ⌜markedAt K.D.ns sn n⌝ ∗ rsrvM K j n sr.cur ss.cur)) ∨ rgCr rg))
  | .unm => iprop(∃ sr ss : DurFs.DurSt, DurFs.durSt rg.dr sr ∗ DurFs.durSt rg.ds ss ∗ ⌜sr.alt = none ∧ ss.alt = none⌝ ∗
      ((⌜unmarked K.D.ns sn⌝ ∗ rsrvU K j) ∨ rgCr rg))
  | .fresh n g gs => iprop((⌜unmarked K.D.ns sn ∧ N0Ok K.D.ns n⌝ ∗ chosen K.γc n ∗ srvPkg K n j ∗
      rgDisk K j n rg g ∗ rgSnaps K j n rg gs ∗ £ 2) ∨ rgCr rg)
  | .mark n g gs => iprop((⌜marking K.D.ns sn n ∧ N0Ok K.D.ns n⌝ ∗ chosen K.γc n ∗ srvPkg K n j ∗
      rgDisk K j n rg g ∗ rgSnaps K j n rg gs ∗ £ 2 ∗
      (∃ sst : StableAbs, ⌜bootSst K n j sst⌝ ∗
        diskOwnL g (freshDur (K.γs n).cv (K.γs n).g (sidJ j) sst).A ∗ diskOwnS g sst) ∗ snapsOwn gs none ∗
      dghostVar rg.γb (DFrac.own 1) (1 : Nat) ∗ token rg.γF ∗ token rg.γFs) ∨ rgCr rg)
  | .marked n g gs => iprop((⌜markedAt K.D.ns sn n ∧ N0Ok K.D.ns n⌝ ∗ chosen K.γc n ∗ srvPkg K n j ∗
      rgDisk K j n rg g ∗ rgSnaps K j n rg gs ∗ £ 2 ∗
      (∃ sst : StableAbs, ⌜bootSst K n j sst⌝ ∗
        diskOwnL g (freshDur (K.γs n).cv (K.γs n).g (sidJ j) sst).A ∗ diskOwnS g sst) ∗ snapsOwn gs none ∗
      dghostVar rg.γb (DFrac.own 1) (1 : Nat) ∗ token rg.γF ∗ token rg.γFs) ∨ rgCr rg)
  | .rstd n g v => iprop(DurFs.durSt rg.ds ⟨v, none⟩ ∗
      ((⌜markedAt K.D.ns sn n⌝ ∗ rgDisk K j n rg g ∗ £ 1 ∗ ⌜N0Ok K.D.ns n⌝ ∗ chosen K.γc n ∗ srvPkgP K n j ∗
      (∃ (rc : RCtx GF) (X : SrvDur) (svs : List github_com.hashicorp.raft.Server) (A : LogAbs)
          (S : StableAbs),
        deadCoreH (K.γs n) (sidJ j) rc X svs ∗ diskOwnL g A ∗ diskOwnS g S ∗
        ⌜snapHolds v X.lat svs ∧ rc.snapP = snapP (K.γs n) (K.fcs n) ∧ A.m = X.A.m ∧
          A.ci = X.A.ci ∧ A.staged = W64 0 ∧ S = X.D ∧ (∃ I : DiskImg, I.Ok ∧ A = I.absL (W64 0))⌝) ∗
      dghostVar rg.γb (DFrac.own 1) (1 : Nat) ∗ token rg.γF ∗ token rg.γFs) ∨ rgCr rg))
  | .rst n g gs => iprop((⌜markedAt K.D.ns sn n⌝ ∗ rgDisk K j n rg g ∗ rgSnaps K j n rg gs ∗ £ 2 ∗
      ⌜N0Ok K.D.ns n⌝ ∗ chosen K.γc n ∗ srvPkgP K n j ∗
      (∃ (rc : RCtx GF) (X : SrvDur) (svs : List github_com.hashicorp.raft.Server) (A : LogAbs) (S : StableAbs) (lat' : SnapLatest),
        deadCoreH (K.γs n) (sidJ j) rc X svs ∗ diskOwnL g A ∗ diskOwnS g S ∗ snapsOwn gs lat' ∗
        latEquiv X.lat lat' svs ∗
        ⌜rc.snapP = snapP (K.γs n) (K.fcs n) ∧ A.m = X.A.m ∧ A.ci = X.A.ci ∧ A.staged = W64 0 ∧ S = X.D ∧
          (∃ I : DiskImg, I.Ok ∧ A = I.absL (W64 0))⌝) ∗
      dghostVar rg.γb (DFrac.own 1) (1 : Nat) ∗ token rg.γF ∗ token rg.γFs) ∨ rgCr rg)
  | .armed n g gs alb => iprop((⌜markedAt K.D.ns sn n ∧ N0Ok K.D.ns n⌝ ∗ rgDisk K j n rg g ∗ rgSnaps K j n rg gs ∗ £ 3 ∗
      chosen K.γc n ∗ srvPkgP K n j ∗
      srvDurInvRaw (K.γs n) (rcOf K n g gs alb rg.dn) (sidJ j) ∗ srvCrashTok (rcOf K n g gs alb rg.dn) ∗
      armedP rg ∗ token rg.γF ∗ token rg.γFs) ∨ rgCr rg)

/-- **The generation's invariant** (see the file header): the marker's state, the phase's other half and its
resources (each phase with its crashed side). -/
def rgInv (K : HCluster GF) (j : Nat) (rg : RG) : IProp GF :=
  inv rgN iprop(∃ (sn : DurFs.DurSt) (ph : RPh), DurFs.durSt rg.dn0 sn ∗ ghostVar rg.γph (1 : Qp).half ph ∗
      phRes K j rg sn ph)

instance rgInv_persistent K j rg : Persistent (rgInv (GF := GF) K j rg) := by
  unfold rgInv; infer_instance

/-- The main goroutine's half of the phase. -/
def rgPh (rg : RG) (ph : RPh) : IProp GF := ghostVar rg.γph (1 : Qp).half ph

/-- **What the main goroutine starts with** (persistent facts and its resources at the phase `pre`): the three
files' `durable` handles and invariants, the os invariants and the data directory's call permission, raft's
crash-state names unused (`durNamesOwn`), the boot phase `0`, the stores' `Wf` tokens. -/
def rgMain (rg : RG) : IProp GF :=
  iprop(Fs.osInv ∗ Fs.osSharedInv rg.R ∗ Fs.osCallPerm (Fs.callKey rg.R rDir) (1 : Qp).half ∗
    DurFs.durInv rg.dr (fRaft rg.J) ∗ DurFs.durHandle rg.dr (fRaft rg.J) rg.R ∗
    DurFs.durInv rg.ds (fSnap rg.J) ∗ DurFs.durHandle rg.ds (fSnap rg.J) rg.R ∗
    DurFs.durInv rg.dn0 (fN0 rg.J) ∗ DurFs.durHandle rg.dn0 (fN0 rg.J) rg.R ∗
    ⌜Fs.RootsOk rg.R ∧ (rDir, rg.J) ∈ rg.R ∧ (fRaft rg.J).Ok ∧ (fSnap rg.J).Ok ∧ (fN0 rg.J).Ok⌝ ∗
    durNamesOwn rg.dn ∗ dghostVar rg.γb (DFrac.own 1) (0 : Nat) ∗ token rg.γF ∗ token rg.γFs ∗
    rgPh rg .pre)

/-- **What the crash wand keeps** of the boot: the generation's invariant and its token, the three files'
`durable` invariants and crash tokens, the os shared invariant. -/
def rgKeep (K : HCluster GF) (j : Nat) (rg : RG) : IProp GF :=
  iprop(rgInv K j rg ∗ token rg.γk ∗
    DurFs.durInv rg.dr (fRaft rg.J) ∗ DurFs.durCrashTok (GF := GF) rg.dr ∗
    DurFs.durInv rg.ds (fSnap rg.J) ∗ DurFs.durCrashTok (GF := GF) rg.ds ∗
    DurFs.durInv rg.dn0 (fN0 rg.J) ∗ DurFs.durCrashTok (GF := GF) rg.dn0 ∗ Fs.osSharedInv rg.R ∗
    ⌜Fs.RootsOk rg.R ∧ (rDir, rg.J) ∈ rg.R⌝)

end defs

section pc
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk]
  [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors}
variable [sem : go.Semantics] [package_sem : github_com.hashicorp.raft.Assumptions]
variable [disk_sem : github_com.hashicorp.raft.examples.hraftnet.disk.Assumptions]

/-- **Server `j`'s precondition in its generation `L`** (the next one's from a crash; see the file header), at
the statement's Go context `lctx` (`CrashBootWpT`'s `L` has it). -/
def rsrvPc [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS] (K : HCluster GF) (j : Nat) (L : GooseLocalGS GF) :
    IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, { L with goose_go_local_context := lctx }⟩
  iprop(ownGoState ∅ ∗ rsrvGen K j)

end pc

end github_com.hashicorp.raft.examples.hraftnet.rserver

end Perennial
