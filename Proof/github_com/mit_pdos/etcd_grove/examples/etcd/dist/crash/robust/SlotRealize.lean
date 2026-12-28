/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M0 item 6; branches `robust-scaffold-real{,2}/2026-12-09`, not for landing).** Today's slot realizes
the member-disk interface (`Facade.lean`, `NewServerFacade.lean`): `I_slot`, the interface built from today's pieces,
its laws from today's laws, and the bridge back to theorem A.

* `I_slot C cfg id KeepB KeepBc`:
  - `disk` at `.fresh`: `memberFirstL` less proto's rows (`slotDiskF`: the incarnation key's claims entry, key fact
    and wait token, the node's boot token, the store's fresh names and the certificate and revisions' maps, the prefix's
    token or invariant, the areas' leftovers `wal.bootResLeftD0`); at `.image _`: `memberRestart` less proto's rows
    (`slotDiskI`: the restart's facts and `srvCrashImageAt`'s rows but raft's durable state, the vacancy and the
    registry, at the registry name `γm` and the abstract image's `w.σ`, `w.D`, `w.S`);
  - `proto`: at `.fresh`, raft's durable state `RaftState.init`, the vacancy, the snapshot map and the registry (at
    `γm`); at `.image w`, raft's durable state `w.S`, the vacancy and the registry (at `γm`) (R1-slot ruling (a): disk
    and proto agree on `S` through `w`); the snapshot map at an image stays in the disk (inside `snapDirKeep`);
  - `keep`: the generation slot's booted arm (`memberGenSlot`'s): the cluster's facts, the member's facts
    `memberSlotIds`, the keep slot `srvKeepInv` at a fresh registry and its crash token;
  - `code`: `NewServer.specCase`'s rows at the generation's custody (`srvMemberDir (.gen …)`, `srvRaftLogInv`,
    `srvReqIds`, `kvMember`), with their names' agreement.
* Laws: (1) `first` from `memberFirst_of_share.law`, (3) `crash` from `memberKeepS_of_srvKeepInv` and today's crash
  law `memberGen_crash.law` (at `memberKeepS`, which A's `hcrash` is: P6 from `hF0e`, `hR` and the proved
  F/FTP/backend laws), (5) `restCrash` from the same crash law at `memberKeepS`'s pre-boot arm: **proved** over those
  laws. (2) `boot`: proved (`slot_boot`, per arm). (4) `newServer`: proved (`SlotNewServer.lean`, per arm: today's
  `NewServer` step past the slot's closing).
* `etcdBootCOff_viaSlot`: theorem A's statement, proved by `etcdBootCOff_R` at `I_slot` and `I_slot_laws` (so A's
  hypotheses are exactly what the interface's laws need of today's slot; no `sorry`).

Findings (R1-R4) are in `SCAFFOLD.md`'s section "Item 6".
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.ThmA
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.SlotDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.SlotNewServerF
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.SlotNewServerC
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.SlotNewServer0

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (MemberDur)

/-! ## `I_slot`: the interface over today's pieces -/

section split
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **A first start's disk** (`memberFirstL` less proto's rows): at some incarnation key `(pfx, n)`, its claims entry
and key fact, the node's boot token, the wait token, the store's fresh names, the certificate and revisions' maps, the
prefix's token or invariant, and the areas with a first start's leftovers. -/
def slotDiskF (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) : IProp GF :=
  iprop(∃ (n : Nat) (x : GName) (γs : srvApi.KVSNames) (cok rev : GName), ⌜x = γs.slog⌝ ∗
    ((idPfxOf (W16 (uint.Z id)), n) ↪[C.cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry) ∗
      idKeyFactAt C.fs (idPfxOf (W16 (uint.Z id)), n) x ∗
      nodeBootG C.γ.cl srvClusterN C.ps C.ctxs id C.bl) ∗
    idWaitTokAt C.wn (idPfxOf (W16 (uint.Z id)), n) ∗
    (srvApi.newServerStoreFreshA (GF := GF) γs ∗ ghostMapAuth cok 1 (∅ : GMap w64 mvcc.Log) ∗
      ghostMapAuth rev 1 (∅ : GMap w64 Unit)) ∗
    (idPfxTok C.gen (idPfxOf (W16 (uint.Z id))) ∨ idPfxInv C.gen (idPfxOf (W16 (uint.Z id)))) ∗
    wal.bootResLeftD0 cfg)

/-- `srvCrashImageAt`'s rows but raft's durable state, the vacancy and the registry (copied in its order). -/
def slotImgRest (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) (S : RaftState)
    (σ : StorContents) (i : w64) (A : List EntryModel) (D : backend.Data) (m : Membership) : IProp GF :=
  iprop(⌜ρ.rd.raft.raft = γ ∧ ρ.rd.kv.c0 = W64 0⌝ ∗ srvRLogLb ρ.rd.raft A ∗
    ⌜uint.Z i = uint.Z ρ.rd.raft.ai0 + A.length ∧
      (imageRestAt ρ.rd.kv γ.boot i (ρ.rd.raft.pre ++ A) D ∨
        (i = W64 0 ∧ D.lookup go!"alarm" = none ∧
          imageRestAt ρ.rd.kv γ.boot i (ρ.rd.raft.pre ++ A) (D.insert go!"alarm" ∅))) ∧
      imageStOk (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) ∧
      -- (claim tie A3 G2(a)) the stored claim is its log's (`srvCrashImageAt`'s)
      (claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim ρ.rd.kv (ρ.rd.raft.pre ++ A) ∧ mvcc.svKeyOk D)⌝ ∗
    (∃ u : Bool, mvcc.api.mvccImage D (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) u) ∗
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) ∗
    confAt γ.cl (uint.nat i) m ∗ confRowW γ.cl i D m ∗
    wal.crashImageR γ.cl S σ ∗
    (∃ Hs : WalHist, srvFilesCH dd id σ Hs D ∗ walDanglingValid γ.cl (γ.snapLoc id) Hs) ∗
    (∃ (γd γm : GName) (c : Nat),
      ⌜γ.snapLoc id = some γd⌝ ∗ snapRowB2 γ dd σ i γd c ∗
      snapDirKeepR (config.snapDirOf dd) γd (srvImageM γ)
        (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗
      (∃ C : IProp GF, snapDirPre (config.snapDirOf dd) γd (srvImageM γ)
        (fun j => monoNatLbOwn γm (uint.nat j + 1)) C) ∗
      monoNatAuthOwn γm 1 c))

/-- **An image's disk** (`memberRestart` less proto's rows), at the registry name `γm` of the image's writer and the
WAL's records `σ`, backend data `D` and raft's durable state `S` of the abstract image: the restart's facts and the
image's rows but raft's durable state, the vacancy and the registry. -/
def slotDiskI (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) (γm : GName)
    (σ : StorContents) (D : backend.Data) (S : RaftState) : IProp GF :=
  iprop(∃ ρo : ReqNames, ⌜memberNmOk C.γk ρo⌝ ∗ etcdstart.memberRestartFacts { C.γ with reg := γm } ρo id ∗
    ∃ (i : w64) (A : List EntryModel) (m : Membership),
      slotImgRest { C.γ with reg := γm } ρo id cfg.DataDir' S σ i A D m)

/-- The disk, by the abstract state's case: an image's at its records, data and raft state (C2: the abstract image
has no more). -/
def slotDisk (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) (γm : GName) :
    MemberDur → IProp GF
  | .fresh => slotDiskF C cfg id
  | .image w => slotDiskI C cfg id γm w.σ w.D w.S

/-- **`memberFirstL` splits into a first start's disk and protocol state** (and back, `slot_memberFirstL`), at its
registry name. -/
theorem memberFirstL_slot (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) :
    memberFirstL (GF := GF) C cfg id ⊢ ∃ γm : GName, slotDiskF C cfg id ∗ slotProtoF C id γm := by
  unfold memberFirstL etcdstart.memberSliceK slotDiskF slotProtoF
  iintro ⟨%n, %x, %γs, %cok, %rev, %reg, %Hx, ⟨⟨Ha, Hk, ⟨Hnb, Hrs, Hnv⟩, Hsd⟩, Hwt, ⟨Hsf, Hc, Hr, Hreg⟩, Ht⟩, Hw⟩
  iexists reg
  isplitl [Ha Hk Hnb Hwt Hsf Hc Hr Ht Hw]
  · iexists n, x, γs, cok, rev
    isplitr
    · ipureintro; exact Hx
    isplitl [Ha Hk Hnb]
    · iframe
    isplitl [Hwt]
    · iexact Hwt
    isplitl [Hsf Hc Hr]
    · iframe
    iframe
  · iframe

theorem slot_memberFirstL (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (γm : GName) :
    slotDiskF (GF := GF) C cfg id ∗ slotProtoF C id γm ⊢ memberFirstL C cfg id := by
  unfold memberFirstL etcdstart.memberSliceK slotDiskF slotProtoF
  iintro ⟨⟨%n, %x, %γs, %cok, %rev, %Hx, ⟨Ha, Hk, Hnb⟩, Hwt, ⟨Hsf, Hc, Hr⟩, Ht, Hw⟩, ⟨Hrs, Hnv, Hsd, Hreg⟩⟩
  iexists n, x, γs, cok, rev, γm
  isplitr
  · ipureintro; exact Hx
  isplitl [Ha Hk Hnb Hrs Hnv Hsd Hwt Hsf Hc Hr Hreg Ht]
  · isplitl [Ha Hk Hnb Hrs Hnv Hsd]
    · iframe
    iframe
  iexact Hw

/-- **`srvCrashImageAt` splits** into the vacancy, the registry and the rest. -/
theorem srvCrashImageAt_slot [HasExt reflectExt] (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) (S : RaftState)
    (σ : StorContents) (i : w64) (A : List EntryModel) (D : backend.Data) (m : Membership)
    (M : GMap Loc MemStorNamesRec) :
    srvCrashImageAt (GF := GF) γ ρ id dd S σ i A D m M ⊢
      raftState γ.cl id S ∗ nodeVacant γ.cl id ∗ (letI : MemStorReg GF := ⟨γ.reg⟩; memStorRegAuth M) ∗
        slotImgRest γ ρ id dd S σ i A D m := by
  unfold srvCrashImageAt slotImgRest
  iintro ⟨Hnv, Hrs, Hp1, Hlb, Hp2, Hu, Hci, Hca, Hcw, Hwi, Hreg, Hfs, Hsn⟩
  iframe

theorem slot_srvCrashImageAt [HasExt reflectExt] (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) (S : RaftState)
    (σ : StorContents) (i : w64) (A : List EntryModel) (D : backend.Data) (m : Membership)
    (M : GMap Loc MemStorNamesRec) :
    raftState γ.cl id S ∗ nodeVacant γ.cl id ∗ (letI : MemStorReg GF := ⟨γ.reg⟩; memStorRegAuth M) ∗
        slotImgRest γ ρ id dd S σ i A D m ⊢
      srvCrashImageAt (GF := GF) γ ρ id dd S σ i A D m M := by
  unfold srvCrashImageAt slotImgRest
  iintro ⟨Hrs, Hnv, Hreg, Hp1, Hlb, Hp2, Hu, Hci, Hca, Hcw, Hwi, Hfs, Hsn⟩
  iframe

/-- **`memberRestart` splits** into an image's disk and protocol state, at the image's registry name. -/
theorem memberRestart_slot [HasExt reflectExt] (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) :
    memberRestart (GF := GF) C id cfg.DataDir' ⊢
      ∃ (γm : GName) (σ : StorContents) (D : backend.Data) (S : RaftState),
        slotDiskI C cfg id γm σ D S ∗ slotProtoI C id γm S := by
  unfold memberRestart srvCrashImage slotDiskI slotProtoI
  iintro ⟨%ρo, %γ', %Hγ, #Hrf, %S, %σ, %i, %A, %D, %m, %M, Himg⟩
  obtain ⟨⟨r, rfl⟩, Hnm⟩ := Hγ
  ihave H := srvCrashImageAt_slot _ _ _ _ _ _ _ _ _ _ _ $$ Himg
  icases H with ⟨Hrs, Hnv, Hreg, Hrest⟩
  iexists r, σ, D, S
  isplitl [Hrest]
  · iexists ρo
    isplitr
    · ipureintro; exact Hnm
    isplitr
    · iexact Hrf
    iexists i, A, m
    iexact Hrest
  · iframe

theorem slot_memberRestart [HasExt reflectExt] (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (γm : GName) (σ : StorContents) (D : backend.Data) (S : RaftState) :
    slotDiskI (GF := GF) C cfg id γm σ D S ∗ slotProtoI C id γm S ⊢ memberRestart C id cfg.DataDir' := by
  unfold memberRestart srvCrashImage slotDiskI slotProtoI
  iintro ⟨⟨%ρo, %Hnm, #Hrf, %i, %A, %m, Hrest⟩, Hrs, Hnv, %M, Hreg⟩
  iexists ρo, { C.γ with reg := γm }
  isplitr
  · ipureintro; exact ⟨⟨γm, rfl⟩, Hnm⟩
  isplitr
  · iexact Hrf
  iexists S, σ, i, A, D, m, M
  iapply slot_srvCrashImageAt
  iframe

/-- **`memberGen` is the cluster's facts and a disk with its protocol state, at some name and abstract state.** -/
theorem memberGen_slot [HasExt reflectExt] (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) :
    memberGen (GF := GF) C cfg id ⊢
      etcdstart.clusterFacts C.γ C.γk C.issued C.cnt C.wn C.fs C.gen ∗
        ∃ (γm : GName) (ds : MemberDur), slotDisk C cfg id γm ds ∗ slotProto C id γm ds := by
  unfold memberGen
  iintro ⟨#Hcf, (Hf | Hr)⟩
  · ihave H := memberFirstL_slot C cfg id $$ Hf
    icases H with ⟨%γm, Hd, Hp⟩
    iframe Hcf
    iexists γm, MemberDur.fresh
    simp only [slotDisk, slotProto]
    iframe
  · ihave H := memberRestart_slot C cfg id $$ Hr
    icases H with ⟨%γm, %σ, %D, %S, Hd, Hp⟩
    iframe Hcf
    iexists γm, MemberDur.image ⟨σ, D, S⟩
    simp only [slotDisk, slotProto]
    iframe

theorem slot_memberGen [HasExt reflectExt] (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (γm : GName) (ds : MemberDur) :
    etcdstart.clusterFacts (GF := GF) C.γ C.γk C.issued C.cnt C.wn C.fs C.gen ∗
        slotDisk C cfg id γm ds ∗ slotProto C id γm ds ⊢
      memberGen C cfg id := by
  unfold memberGen
  iintro ⟨#Hcf, Hd, Hp⟩
  iframe Hcf
  cases ds with
  | fresh =>
    simp only [slotDisk, slotProto]
    ileft
    iapply slot_memberFirstL
    iframe
  | image w =>
    simp only [slotDisk, slotProto]
    iright
    iapply slot_memberRestart
    iframe

end split

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The keep**: the generation slot's booted arm (`memberCrash.memberGenSlot`'s), with the cluster's facts: the
member's facts, the keep slot `srvKeepInv` at the generation's fresh registry `r` and its crash token. Not at `γm`:
today's boot allocates a fresh registry (P4-23), which its crash law does not relate to the next image's (`crash.law`'s
`∃ γm'`). -/
def slotKeep (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (KeepB KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF) (γm : GName) (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iprop(memberCrash.memberClusterFacts C ∗
    ∃ (r γd : GName) (Sr : RaftState) (kr : SrvKeepKey GF) (γph γt : GName),
      ⌜memberCrash.memberKrOk C.γk kr⌝ ∗ memberCrash.memberSlotIds C id γd L ∗
      srvKeepInv (lctx := lctx) { C.γ with reg := r } id cfg.DataDir' γd Sr (memberCrash.memberKbOf id KeepB L)
        (memberCrash.memberKbcOf id KeepBc L) kr γph γt L ∗ token (GF := GF) γt)

/-- **The boot program's side** (`NewServer.specCase`'s rows that the slot and the boot fed): the generation's
custody's data directory at the keep slot's names, raft's log invariant, the request ids and the KV member, at request
names whose KV names agree with the cluster's, the directory state's mode. (C3) And the two facts of the request names
`NewServer`'s step reads that `memberNmOk` does not give: raft's names are the member's (`memberBoot`'s and
`memberRestartBoot`'s first conjunct, at the registry `r`) and auth off (`ρ.rd.kv.au = false`, both boots'). -/
def slotCode (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (KeepB KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF) (γm : GName) (L : GooseLocalGS GF) (ds : MemberDur) :
    IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iprop(∃ (r γph γt : GName) (kr : SrvKeepKey GF) (dsd : DirState) (ρ : ReqNames) (E₀ : apply.AEnv GF),
    ⌜slotDirOf C.ctxs ds dsd ∧ memberNmOk C.γk ρ ∧ srvModeOk dsd ρ.rd.kv ∧
      ρ.rd.raft = ⟨{ C.γ with reg := r }, [], W64 0⟩ ∧ ρ.rd.kv.au = false⌝ ∗
    srvMemberDir (.gen ⟨inferInstance, inferInstance, inferInstance⟩ L γph γt kr
        (memberCrash.memberKbOf id KeepB) (memberCrash.memberKbcOf id KeepBc))
      { C.γ with reg := r } ρ id cfg.DataDir' dsd ∗
    srvRaftLogInv ρ.rd.raft ∗ srvReqIds ρ E₀ id ∗ MemberDir.kvMember ρ E₀)

/-- **Today's slot as a member-disk interface.** -/
abbrev I_slot (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (KeepB KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF) : MemberDiskI GF where
  disk γm L ds := slotDisk (hG := ⟨G, atCtx L⟩) C cfg id γm ds
  proto γm L ds := slotProto (hG := ⟨G, atCtx L⟩) C id γm ds
  keep := slotKeep C cfg id KeepB KeepBc
  code := slotCode C cfg id KeepB KeepBc

end defs

/-! ## Its laws from today's -/

section laws

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- `I_slot` at member `i` of a deployment, at the start's names and bootstrap log. -/
abbrev I_slotD (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (KeepB KeepBc : GooseLocalGS etcdDistGF → SrvKN etcdDistGF → IProp etcdDistGF) : MemberDiskI etcdDistGF :=
  I_slot (memberClD c d boot) (memberCfgD d i) (memberIdD d i) KeepB KeepBc

/-- **(1) first, proved** from `memberFirst_of_share.law` (proved: `memberFirst_of_share_law_holds`): today's
`memberPcD` is `memberPcRD` at `I_slot` (`memberGen_slot`). -/
theorem I_slot_first [HasExt reflectExt] (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (KeepB KeepBc : GooseLocalGS etcdDistGF → SrvKN etcdDistGF → IProp etcdDistGF)
    (hFirst : memberFirst_of_share.law c d boot i) :
    MemberDiskI.first.law (I_slotD c d boot i KeepB KeepBc) c d boot i := by
  intro L m σ hL hm hS
  iintro Hsh Hfs Hgs
  imod (hFirst L m σ hL hm hS) $$ Hsh Hfs Hgs with Hpc
  iunfold memberPcD at Hpc
  icases Hpc with ⟨Hpc, #Hdf⟩
  iunfold memberPc at Hpc
  icases Hpc with ⟨Hg, Hgs⟩
  ihave H := memberGen_slot (hG := ⟨G, atCtx L⟩) (memberClD c d boot) (memberCfgD d i) (memberIdD d i) $$ Hg
  icases H with ⟨#Hcf, %γm, %ds, Hd, Hp⟩
  imodintro
  iunfold memberPcRD
  isplitl [Hd Hp Hgs]
  · iunfold memberPcR
    isplitl [Hd Hp]
    · iunfold memberGenR
      isplitr
      · iexact Hcf
      iexists γm, ds
      isplitl [Hd]
      · iexact Hd
      iexact Hp
    · iexact Hgs
  · iexact Hdf

/-- Today's crash law at `memberKeepS` (A's `hcrash`, P6). -/
abbrev slotCrashLaw (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (KeepB KeepBc : GooseLocalGS etcdDistGF → SrvKN etcdDistGF → IProp etcdDistGF) : Prop :=
  memberGen_crash.law (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
    (memberCrash.memberKeepS (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
      (memberCrash.memberKeepFOf (memberClD c d boot) (memberCfgD d i) (memberIdD d i) KeepB KeepBc)
      KeepB KeepBc)
    etcdCQ

/-- **(5) restCrash, proved** from today's crash law at `memberKeepS`'s pre-boot arm (the cluster's facts and
`▷ memberGen`; `slot_memberGen` under the later), then `memberGen_slot` at the next generation. -/
theorem I_slot_restCrash [HasExt reflectExt] (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (KeepB KeepBc : GooseLocalGS etcdDistGF → SrvKN etcdDistGF → IProp etcdDistGF)
    (hcrash : slotCrashLaw c d boot i KeepB KeepBc) :
    MemberDiskI.restCrash.law (I_slotD c d boot i KeepB KeepBc) (memberClD c d boot) etcdCQ := by
  intro L L' V' hL hL'
  iintro #Hcf Hg Hlc #Hcr Hrest Hic Hosi
  ihave Hk : memberCrash.memberKeepS (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
      (memberCrash.memberKeepFOf (memberClD c d boot) (memberCfgD d i) (memberIdD d i) KeepB KeepBc)
      KeepB KeepBc L $$ [Hg]
  · iunfold memberCrash.memberKeepS
    iright; iright
    isplitr
    · iunfold memberCrash.memberClusterFacts
      iexact Hcf
    inext
    icases Hg with ⟨%γm, %ds, Hd, Hp⟩
    iapply (slot_memberGen (hG := ⟨G, atCtx L⟩) (memberClD c d boot) (memberCfgD d i) (memberIdD d i) γm ds)
    isplitr
    · iexact Hcf
    isplitl [Hd]
    · iexact Hd
    iexact Hp
  imod (hcrash L L' V' hL hL') $$ Hk Hlc Hcr Hrest Hic Hosi with Hg'
  ihave H := memberGen_slot (hG := ⟨G, atCtx L'⟩) (memberClD c d boot) (memberCfgD d i) (memberIdD d i) $$ Hg'
  icases H with ⟨-, %γm, %ds, Hd, Hp⟩
  imodintro
  iexists γm, ds
  isplitl [Hd]
  · iexact Hd
  iexact Hp

/-- **(3) crash, proved** from the keep slot's crash step (`memberKeepS_of_srvKeepInv`: the slot's credits pay it)
and today's crash law, then `memberGen_slot` at the next generation. -/
theorem I_slot_crash [HasExt reflectExt] (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (KeepB KeepBc : GooseLocalGS etcdDistGF → SrvKN etcdDistGF → IProp etcdDistGF)
    (hcrash : slotCrashLaw c d boot i KeepB KeepBc) :
    MemberDiskI.crash.law (I_slotD c d boot i KeepB KeepBc) etcdCQ := by
  intro L L' V' γm hL hL'
  simp only [I_slotD, I_slot]
  iintro Hk Hlc #Hcr Hrest Hic Hosi
  -- (F10) today's crash law takes one credit; the other four are dropped
  icases (lc_split (n := 1) (m := 4)).1 $$ Hlc with ⟨Hlc, -⟩
  iunfold slotKeep at Hk
  icases Hk with ⟨#Hcf, %r, %γd, %Sr, %kr, %γph, %γt, %hkr, #Hids, #Hinv, Htk⟩
  imod (memberCrash.memberKeepS_of_srvKeepInv (memberClD c d boot) (memberCfgD d i) (memberIdD d i) r γd Sr
      KeepB KeepBc kr γph γt L hkr) $$ [Hlc Htk] with ⟨Hlc, Hks⟩
  · iframe Hcf Hlc Hids Hinv Hcr Htk
  imod (hcrash L L' V' hL hL') $$ Hks Hlc Hcr Hrest Hic Hosi with Hg'
  ihave H := memberGen_slot (hG := ⟨G, atCtx L'⟩) (memberClD c d boot) (memberCfgD d i) (memberIdD d i) $$ Hg'
  icases H with ⟨-, %γm', %ds, Hd, Hp⟩
  imodintro
  iexists γm', ds
  isplitl [Hd]
  · iexact Hd
  iexact Hp

open etcdstart in
/-- **(2) boot at `I_slot`**, over the bootstrap log's marshalling (from the protobuf package's initialization). By
the abstract state's case, today's `member_crash_boot` `NewServer` step up to the generation slot's closing
(`MemberCrashBoot.lean`), with P3's boot (`memberGen_boot_law_holds`) inlined per arm (its post's disjunction does not
say which arm, which `code`'s `slotDirOf` needs):
- `.fresh`: `slot_memberFirstL`, `memberBoot_of_sliceK`, T3's one-shots, the backend open's token and file one-shot,
  `srvKeepFirst_alloc` (2 credits), `idKeyFact_pfxOk` for `memberSlotIds`;
- `.image w`: `slot_memberRestart`, `memberRestartFacts_alloc`, `srvCrashImage_splitK`, `srvKeepRestart_alloc` (4
  credits), `idKeyFact_pfxOk`.
In both the keep is the slot's booted arm's and the rows left are `code`'s (`srvMemberDir (.gen …)` at the key
`srvKeyF ρ …`/`srvKeyR ρo γm D`, `srvReqIds_intro`, `MemberDir.kvMember_intro`). -/
theorem slot_boot [HasExt reflectExt] (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (KeepB KeepBc : GooseLocalGS etcdDistGF → SrvKN etcdDistGF → IProp etcdDistGF)
    (Hcok : memberClOk C)
    (hm : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      isPkgInit (PROP := IProp etcdDistGF) pkg_id.google_golang_org.protobuf.proto ⊢
        bootMarshal (GF := etcdDistGF) C.ps C.ctxs C.bl) :
    MemberDiskI.boot.law (I_slot C cfg id KeepB KeepBc) C id := by
  intro L γm ds
  have hmL := hm L
  try simp only at hmL
  have ⟨hiss, hwn, hfs, hgen, hc0, hch, hlog, hvs, hklg, hpo, hns, hcau, hlt⟩ := Hcok
  have γmv : mvcc.api.MvccName := Classical.choice mvcc.api.mvccApi_names_nonempty_law_holds.1
  cases ds with
  | fresh =>
    simp only [slotDisk, slotProto]
    letI hG : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩
    iintro #Hpp #Hcf #Hnbg Hd Hp Hlc4 Hnc
    ihave #Hm : bootMarshal (GF := etcdDistGF) C.ps C.ctxs C.bl $$ []
    · iapply hmL; iexact Hpp
    ihave Hfl := slot_memberFirstL (hG := hG) C cfg id γm $$ [Hd Hp]
    · isplitl [Hd]
      · iexact Hd
      iexact Hp
    iunfold memberFirstL at Hfl
    icases Hfl with ⟨%n, %x, %γs, %cok, %rev, %reg, %Hx, Hsl, Hwb⟩
    -- (#90 pg13) at the mode `none` no registration right
    ihave Hspn := spWand_vac (GF := etcdDistGF) (γk := C.γk) id (lease.Mode.none = .revocable) (fun h => nomatch h)
    imod (memberBoot_of_sliceK C.γ C.ps C.ctxs C.bl reg C.issued C.cnt C.wn C.fs C.gen C.γk
        (fun _ => srvFloorFacts (GF := etcdDistGF) γs.slog) id γmv γs cok rev x Hx hiss hwn hfs hgen hc0 hch hlog hcau
        hvs .none lease.runCfg_none hklg (fun h => nomatch h) hpo rfl hns n {} hlt
        (⊤ \ ↑memberRobustN)) $$ Hm Hcf Hsl Hspn with ⟨%ρ, %Hρ, Hmb⟩
    have Hkc : memberNmOk C.γk ρ := Hρ.2.2.2.2.2
    iunfold memberBoot at Hmb
    icases Hmb with ⟨%Hρb, %Hnsn, Hsp, ⟨Hnb, Hrs, Hv⟩, #Hsrl, #Hidc, #Hpfxi, #Hidk, #HNZ0, #Hpmint, #Hrdctx,
      Hids, Hwtok, Hidx, Hcokm, Hrev, Hnk, Hlw, #Hkvinv, Hreg, %γd, %Hsloc, Hsdir⟩
    icases (lc_split (n := 2) (m := 2)).1 $$ Hlc4 with ⟨Hlc2, -⟩
    imod (dghostVar_alloc (GF := etcdDistGF) (none : Option SrvOpenKeyT)) with ⟨%γc, Hγc⟩
    imod (dghostVar_alloc (GF := etcdDistGF) false) with ⟨%γi, Hγi⟩
    imod (token_alloc (GF := etcdDistGF)) with ⟨%γo, Hγo⟩
    imod (token_alloc (GF := etcdDistGF)) with ⟨%γoq, Hγoq⟩
    imod (dghostVar_alloc (GF := etcdDistGF) (none : Option Fs.Ino)) with ⟨%γbk, Hγbk⟩
    icases dghostVar_split γbk (none : Option Fs.Ino) (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)
      $$ [Hγbk] with ⟨Hγbk, Hγbkr⟩
    · rw [DFrac.op_own, Qp.half_add_half]; iexact Hγbk
    imod (srvKeepFirst_alloc cfg { C.γ with reg := reg } id γd
      (memberCrash.memberKbOf id KeepB L) (memberCrash.memberKbcOf id KeepBc L)
      (fun a x γw γdr => srvKeyF ρ { C.γ with reg := reg } γc γi γo γoq a (fun _ => iprop(True)) x γw γbk γd γdr)
      γc γo γoq γbk (fun _ _ _ _ _ _ hk => ⟨hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.1, hk.2.2.1, hk.2.2.2.2.1,
        hk.2.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.2.1, ⟨reg, hk.2.1⟩, hk.2.2.2.2.2.2.2.2.2.2.1,
        hk.2.2.2.2.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.2.2.2.2⟩)
      Hsloc (⊤ \ ↑memberRobustN) walN_sub_robustMask)
      $$ [Hlc2 Hnc Hwb Hrs Hv Hsdir Hγbkr]
      with ⟨Hnc, %xa, %γph, %γt, %a, %γw, %γdr, Hwbk, Hva, #Hkinv, Hph, Htkt, Hcw, Hcdr⟩
    · iframe
    imod (idKeyFact_pfxOk _ _ _ _ _ _ _ _ (⊤ \ ↑memberRobustN) idClusterN_sub_robustMask)
      $$ Hidc Hidk with %Hpok
    ihave #Hsids : memberCrash.memberSlotIds C id γd L $$ []
    · iunfold memberCrash.memberSlotIds
      isplitr
      · ipureintro
        refine ⟨Hsloc, ?_⟩
        rw [← Hρb.2.2.2.2.1]; exact Hpok
      isplitr
      · rw [show C.gen = ρ.ids.gen from (Hkc.2.trans Hcok.2.2.2.1).symm, ← Hρb.2.2.2.2.1]
        iexact Hpfxi
      iexact Hnbg
    iunfold wal.bootResLeftKA at Hwbk
    icases Hwbk with ⟨-, Hwa⟩
    obtain ⟨hraft, hc0', hch', hlog', hpfx, hΦs, hNx, hslg, hrau, -⟩ := Hρb
    imodintro
    iframe Hnc
    isplitr [Htkt]
    · iunfold slotCode
      iexists reg, γph, γt,
        srvKeyF ρ { C.γ with reg := reg } γc γi γo γoq a (fun _ => iprop(True)) xa γw γbk γd γdr,
        DirState.fresh C.ctxs, ρ, env₀ γmv γs rev (srvApi.kvNx ρ.rd)
      isplitr
      · ipureintro
        exact ⟨rfl, Hkc, trivial, hraft, hrau⟩
      isplitl [Hwa Hva Hph Hnb Hreg Hγc Hγi Hγbk Hγo Hγoq Hcw Hcdr]
      · simp only [srvMemberDir]
        iexists γd, γc, γi, γo, γoq, a, (fun _ => iprop(True)), xa, γw, γbk, γdr
        isplitr
        · ipureintro; exact ⟨rfl, Hsloc⟩
        isplitl [Hγc]
        · iexact Hγc
        isplitl [Hγi]
        · iexact Hγi
        isplitl [Hγbk]
        · iexact Hγbk
        isplitl [Hγo]
        · iexact Hγo
        isplitl [Hγoq]
        · iexact Hγoq
        isplitl [Hcw]
        · iexact Hcw
        isplitl [Hcdr]
        · iexact Hcdr
        isplitl [Hwa]
        · iExactEq Hwa; rfl
        isplitl [Hva]
        · iexact Hva
        isplitr
        · iExactEq Hkinv; rfl
        isplitl [Hph]
        · iexact Hph
        isplitl [Hnb]
        · iExactEq Hnb; rfl
        iunfold memStorRegAuth; iExactEq Hreg; rfl
      isplitr
      · iexact Hsrl
      isplitl [Hids Hwtok]
      · iapply (srvReqIds_intro_nr ρ _ id hpfx (Hcok.lm_ne Hkc))
        isplitr
        · iexact Hidc
        isplitr
        · iexact Hpfxi
        isplitr
        · iexact Hidk
        isplitr
        · iexact HNZ0
        isplitl [Hids]
        · iexact Hids
        isplitl [Hwtok]
        · iexact Hwtok
        isplitr
        · iexact Hpmint
        iexact Hrdctx
      iapply (MemberDir.kvMember_intro ρ _ hc0' hch' hlog' hNx)
      isplitr
      · (try simp only [kvInvM_false])
        iexact Hkvinv
      isplitl [Hidx]
      · iexact Hidx
      isplitl [Hcokm]
      · iexact Hcokm
      isplitl [Hrev]
      · iexact Hrev
      isplitl [Hnk]
      · iexact Hnk
      iexact Hlw
    · iunfold slotKeep
      isplitr
      · iunfold memberCrash.memberClusterFacts
        iexact Hcf
      iexists reg, γd, RaftState.init,
        srvKeyF ρ { C.γ with reg := reg } γc γi γo γoq a (fun _ => iprop(True)) xa γw γbk γd γdr, γph, γt
      iframe Htkt Hsids
      isplitr
      · ipureintro; exact memberCrash.memberKrOk_keyF _ γc γi γo γoq a _ xa γw γbk γd γdr Hkc
      iExactEq Hkinv; rfl
  | image w =>
    simp only [slotDisk, slotProto]
    letI hG : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩
    iintro #Hpp #Hcf #Hnbg Hd Hp Hlc4 Hnc
    ihave Hr := slot_memberRestart (hG := hG) C cfg id γm w.σ w.D w.S $$ [Hd Hp]
    · isplitl [Hd]
      · iexact Hd
      iexact Hp
    iunfold memberRestart at Hr
    icases Hr with ⟨%ρo, %γ', ⟨%Hγ', %Hkc⟩, #Hrf, Himg⟩
    obtain ⟨r, rfl⟩ := Hγ'
    imod (memberRestartFacts_alloc mvcc.api.mvccApi_names_nonempty_law_holds { C.γ with reg := r } ρo id
        (⊤ \ ↑memberRobustN) idClusterN_sub_robustMask) $$ Hrf with ⟨%ρ, %E₀, %Φs, ⟨%Hrn, %Hgn⟩, Hrb⟩
    have Hkc' : memberNmOk C.γk ρ := ⟨kvCongr_trans Hrn.2.1.symm Hkc.1, Hgn.trans Hkc.2⟩
    iunfold srvCrashImage at Himg
    icases Himg with ⟨%S, %σ, %ix, %A, %D, %mb, %Mi, Himg⟩
    imod srvCrashImage_splitK _ ρo id _ S σ ix A D mb Mi (⊤ \ ↑memberRobustN) $$ Himg
      with ⟨%γm', %γd', %x, %Hsl, Hrest, Hva, Hrs, Hct, Hsk⟩
    imod (srvKeepRestart_alloc { C.γ with reg := r } id cfg.DataDir' γd' S
      (memberCrash.memberKbOf id KeepB L) (memberCrash.memberKbcOf id KeepBc L)
      (srvKeyR ρo γm' D) ρo γm' γd' D x (⊤ \ ↑memberRobustN) Hsl (srvKeyR_at ρo γm' D _))
      $$ [Hlc4 Hrs Hct Hsk] with ⟨%γph, %γt, #Hkinv, Hph, Htkt⟩
    · iframe
    iunfold memberRestartBoot at Hrb
    icases Hrb with ⟨%Hρb, %Hnsn, #Hsrl, #Hidc, #Hpfxi, #Hidk, #HNZ0, #Hpmint, #Hrdctx, Hids, Hwtok, Hkvs,
      Hcokm, Hrev, Hrd, Hlw, #Hkvinv⟩
    imod (idKeyFact_pfxOk _ _ _ _ _ _ _ _ (⊤ \ ↑memberRobustN) idClusterN_sub_robustMask)
      $$ Hidc Hidk with %Hpok
    ihave #Hsids : memberCrash.memberSlotIds C id γd' L $$ []
    · iunfold memberCrash.memberSlotIds
      isplitr
      · ipureintro
        refine ⟨Hsl, ?_⟩
        rw [← Hρb.2.2.2.2.1]; exact Hpok
      isplitr
      · rw [show C.gen = ρ.ids.gen from (Hkc'.2.trans Hcok.2.2.2.1).symm, ← Hρb.2.2.2.2.1]
        iexact Hpfxi
      iexact Hnbg
    obtain ⟨hraft, hc0', hch', hlog', hpfx, hΦs, hNx, hslg, hrau, -⟩ := Hρb
    imodintro
    iframe Hnc
    isplitr [Htkt]
    · iunfold slotCode
      iexists r, γph, γt, srvKeyR ρo γm' D, DirState.crashed ⟨ρo, S, σ, ix, A, D, mb, Mi⟩, ρ, E₀
      isplitr
      · ipureintro
        refine ⟨trivial, Hkc', ⟨hrau, ?_⟩, hraft, hrau⟩
        have h := lease.bootCfg_lm (lease.bootCfg_of_run (on := false) hslg)
        rw [h]; decide
      isplitl [Hrest Hva Hph]
      · simp only [srvMemberDir]
        isplitr
        · ipureintro; exact ⟨Hrn, Hnsn⟩
        iexists γm', γd'
        isplitr
        · ipureintro; exact ⟨rfl, Hsl⟩
        isplitl [Hrest]
        · iExactEq Hrest; rfl
        isplitl [Hva]
        · iexists x; iexact Hva
        isplitr
        · iExactEq Hkinv; rfl
        iexact Hph
      isplitr
      · iexact Hsrl
      isplitl [Hids Hwtok]
      · iapply (srvReqIds_intro_nr ρ E₀ id hpfx (Hcok.lm_ne Hkc'))
        isplitr
        · iexact Hidc
        isplitr
        · iexact Hpfxi
        isplitr
        · iexact Hidk
        isplitr
        · iexact HNZ0
        isplitl [Hids]
        · iexact Hids
        isplitl [Hwtok]
        · iexact Hwtok
        isplitr
        · iexact Hpmint
        iexact Hrdctx
      iapply (MemberDir.kvMember_intro ρ E₀ hc0' hch' hlog' hNx)
      isplitr
      · (try simp only [kvInvM_false])
        iexact Hkvinv
      isplitl [Hkvs]
      · iexact Hkvs
      isplitl [Hcokm]
      · iexact Hcokm
      isplitl [Hrev]
      · iexact Hrev
      isplitl [Hrd]
      · iexact Hrd
      iexact Hlw
    · iunfold slotKeep
      isplitr
      · iunfold memberCrash.memberClusterFacts
        iexact Hcf
      iexists r, γd', S, srvKeyR ρo γm' D, γph, γt
      iframe Htkt Hsids
      isplitr
      · ipureintro; exact memberCrash.memberKrOk_keyR γm' D Hkc
      iExactEq Hkinv; rfl

/-- **(2) boot, proved** (`slot_boot` at member `i`), its marshalling from `wp_MarshalBoot` and the bootstrap log's
wire facts (`bootMarshal_of_spec`). (P3's boot is inlined per arm in `slot_boot`.) -/
theorem I_slot_boot [HasExt reflectExt] (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (KeepB KeepBc : GooseLocalGS etcdDistGF → SrvKN etcdDistGF → IProp etcdDistGF)
    (Hcok : memberClOk (memberClD c d boot)) (Hbf : BootFacts d boot)
    (wp_MarshalBoot : ∀ L : GooseLocalGS etcdDistGF,
      proto.MarshalBootConfChange.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) :
    MemberDiskI.boot.law (I_slotD c d boot i KeepB KeepBc) (memberClD c d boot) (memberIdD d i) :=
  slot_boot (memberClD c d boot) (memberCfgD d i) (memberIdD d i) KeepB KeepBc Hcok
    (fun L => bootMarshal_of_spec (hG := ⟨G, atCtx L⟩) (wp_MarshalBoot L) _ _ _ Hbf.wire)

/-- **(4) newServer, proved** (`SlotNewServer.lean`, per arm). What discharges it, today's `NewServer` step past the slot's closing
(`member_crash_boot`, both arms): a fresh lessor name and its slot (`lessorSlot_allocH`), fresh auth names
(`auth.namesFresh_alloc`), `bootstrap`'s contract (first start: `bootPremiseDistK_of_firstK` from `hBK`; restart:
`hCrashC` with `crashLawFacts_dist`), `NewServer` by `hNSF` (`.fresh`) or `hNSC` (`.crashed`) at `code`'s custody,
and the post into `memberBuiltLK true` (`isServerBuiltC`, `srvStop.slot_intro`, `srvLeaseRd_of_srvInvAt`,
`srvMonitorsOff`). `Hγb` (the cluster's bootstrap log and rule) as today. -/
theorem I_slot_newServer [HasExt reflectExt] (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (KeepB KeepBc : GooseLocalGS etcdDistGF → SrvKN etcdDistGF → IProp etcdDistGF)
    (Hcok : memberClOk (memberClD c d boot))
    (Hγb : c.γ.boot = LogEntry.toEntries boot 0 ∧ c.γ.rule = srvRule (W64 0) c.γ.boot)
    (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (Hbf : BootFacts d boot) (Henv : EtcdEnv d) (Hfips : crypto.fips140.GodebugFips140Off)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hNSF : ∀ (L : GooseLocalGS etcdDistGF) (γph γt : GName) (kr : SrvKeepKey etcdDistGF) (ctxs : List (List w8)),
      NewServer.arm.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (.gen ⟨inferInstance, inferInstance, inferInstance⟩ L γph γt kr
          (memberCrash.memberKbOf (memberIdD d i) KeepB) (memberCrash.memberKbcOf (memberIdD d i) KeepBc))
        (.fresh ctxs))
    (hNSC : ∀ (L : GooseLocalGS etcdDistGF) (γph γt : GName) (kr : SrvKeepKey etcdDistGF) (w : DirImage),
      NewServer.armE.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (.gen ⟨inferInstance, inferInstance, inferInstance⟩ L γph γt kr
          (memberCrash.memberKbOf (memberIdD d i) KeepB) (memberCrash.memberKbcOf (memberIdD d i) KeepBc))
        (.crashed w))
    (hBK : ∀ L : GooseLocalGS etcdDistGF, ∀ [MemStorReg etcdDistGF],
      _root_.Perennial.EtcdGrove.bootstrap.firstK.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hCrashC : ∀ L : GooseLocalGS etcdDistGF, ∀ [MemStorReg etcdDistGF],
      bootstrap.specCrashContract (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    -- (#99 boot9, as `member_crash_boot`) the #99 premises, bundled: on the #99 branches until `corruptLinks_law_holds`
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF)) :
    MemberDiskI.newServer.law (I_slotD c d boot i KeepB KeepBc) c d boot i := by
  -- (batch 3, L8) (4) at the default row is its plain-row form
  refine MemberDiskI.newServer.law_of_none _ c d boot i rfl ?_
  intro L γm ds cv lg hL h3 HEnvOff
  iintro #Hpk #Hzlg #Hcfg #Hdf #Hcfe Hcode
  simp only [I_slotD, I_slot]
  iunfold slotCode at Hcode
  icases Hcode with ⟨%r, %γph, %γt, %kr, %dsd, %ρ, %E₀, %Hp, Hmd, #Hsrl, Hids, Hkvm⟩
  obtain ⟨Hdsd, Hnm, Hmode, hraft, hau⟩ := Hp
  cases ds <;> cases dsd <;> simp only [slotDirOf] at Hdsd
  · -- a first start: `code` at the cluster's contexts (`memberClD`'s, `distCtxs d`: `memberClOf` is not reducible)
    rw [show (memberClD c d boot).ctxs = distCtxs d from rfl] at Hdsd
    subst Hdsd
    iapply (slotNS_fresh c d boot i KeepB KeepBc Hcok Hγb Hd Hcls Hbf Henv Hfips hb hNSF hBK hCL L cv lg r γph γt kr ρ E₀
      hL h3 HEnvOff Hnm hraft hau) $$ Hpk Hzlg Hcfg Hdf Hmd Hsrl Hids Hkvm
  · -- a crash image
    iapply (slotNS_crashed c d boot i KeepB KeepBc Hcok Hγb Hd Hcls Hbf Henv Hfips hb hNSC hCrashC hCL L cv lg r γph γt kr ρ
      E₀ _ hL h3 HEnvOff Hnm Hmode hraft hau) $$ Hpk Hzlg Hcfg Hdf Hmd Hsrl Hids Hkvm

/-- **(4) without `wal.Exist`, proved** (#99 boot9, for the boot-only program): `I_slot_newServer`'s twin over
`slotNS_fresh0`/`slotNS_crashed0` (`NewServer.arm.law` at the crashed case). -/
theorem I_slot_newServer0 [HasExt reflectExt] (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (KeepB KeepBc : GooseLocalGS etcdDistGF → SrvKN etcdDistGF → IProp etcdDistGF)
    (Hcok : memberClOk (memberClD c d boot))
    (Hγb : c.γ.boot = LogEntry.toEntries boot 0 ∧ c.γ.rule = srvRule (W64 0) c.γ.boot)
    (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (Hbf : BootFacts d boot) (Henv : EtcdEnv d) (Hfips : crypto.fips140.GodebugFips140Off)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hNSF : ∀ (L : GooseLocalGS etcdDistGF) (γph γt : GName) (kr : SrvKeepKey etcdDistGF) (ctxs : List (List w8)),
      NewServer.arm.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (.gen ⟨inferInstance, inferInstance, inferInstance⟩ L γph γt kr
          (memberCrash.memberKbOf (memberIdD d i) KeepB) (memberCrash.memberKbcOf (memberIdD d i) KeepBc))
        (.fresh ctxs))
    (hNSC : ∀ (L : GooseLocalGS etcdDistGF) (γph γt : GName) (kr : SrvKeepKey etcdDistGF) (w : DirImage),
      NewServer.arm.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (.gen ⟨inferInstance, inferInstance, inferInstance⟩ L γph γt kr
          (memberCrash.memberKbOf (memberIdD d i) KeepB) (memberCrash.memberKbcOf (memberIdD d i) KeepBc))
        (.crashed w))
    (hBK : ∀ L : GooseLocalGS etcdDistGF, ∀ [MemStorReg etcdDistGF],
      _root_.Perennial.EtcdGrove.bootstrap.firstK.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hCrashC : ∀ L : GooseLocalGS etcdDistGF, ∀ [MemStorReg etcdDistGF],
      bootstrap.specCrashContract (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    -- (#99 boot9, as `member_crash_boot`) the #99 premises, bundled: on the #99 branches until `corruptLinks_law_holds`
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF)) :
    MemberDiskI.newServer0.law (I_slotD c d boot i KeepB KeepBc) c d boot i := by
  -- (batch 3, L8) (4) at the default row is its plain-row form
  refine MemberDiskI.newServer0.law_of_none _ c d boot i rfl ?_
  intro L γm ds cv lg hL h3 HEnvOff
  iintro #Hpk #Hzlg #Hcfg #Hdf #Hcfe Hcode
  simp only [I_slotD, I_slot]
  iunfold slotCode at Hcode
  icases Hcode with ⟨%r, %γph, %γt, %kr, %dsd, %ρ, %E₀, %Hp, Hmd, #Hsrl, Hids, Hkvm⟩
  obtain ⟨Hdsd, Hnm, Hmode, hraft, hau⟩ := Hp
  cases ds <;> cases dsd <;> simp only [slotDirOf] at Hdsd
  · -- a first start: `code` at the cluster's contexts (`memberClD`'s, `distCtxs d`: `memberClOf` is not reducible)
    rw [show (memberClD c d boot).ctxs = distCtxs d from rfl] at Hdsd
    subst Hdsd
    iapply (slotNS_fresh0 c d boot i KeepB KeepBc Hcok Hγb Hd Hcls Hbf Henv Hfips hb hNSF hBK hCL L cv lg r γph γt kr ρ E₀
      hL h3 HEnvOff Hnm hraft hau) $$ Hpk Hzlg Hcfg Hdf Hmd Hsrl Hids Hkvm
  · -- a crash image
    iapply (slotNS_crashed0 c d boot i KeepB KeepBc Hcok Hγb Hd Hcls Hbf Henv Hfips hb hNSC hCrashC hCL L cv lg r γph γt kr ρ
      E₀ _ hL h3 HEnvOff Hnm Hmode hraft hau) $$ Hpk Hzlg Hcfg Hdf Hmd Hsrl Hids Hkvm

/-- **`I_slot`'s laws** from today's: (1), (3), (5) over `memberFirst_of_share.law` and the crash law; (2) over
`wp_MarshalBoot` and the bootstrap log's facts; (4) over `hNSF`, `hNSC`, `hBK`, `hCrashC` and A's deployment facts. -/
theorem I_slot_laws [HasExt reflectExt] (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (KeepB KeepBc : GooseLocalGS etcdDistGF → SrvKN etcdDistGF → IProp etcdDistGF)
    (hok : MemberDiskI.StartOk c d boot)
    (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (Henv : EtcdEnv d) (Hfips : crypto.fips140.GodebugFips140Off)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hFirst : memberFirst_of_share.law c d boot i)
    (hcrash : slotCrashLaw c d boot i KeepB KeepBc)
    (wp_MarshalBoot : ∀ L : GooseLocalGS etcdDistGF,
      proto.MarshalBootConfChange.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hNSF : ∀ (L : GooseLocalGS etcdDistGF) (γph γt : GName) (kr : SrvKeepKey etcdDistGF) (ctxs : List (List w8)),
      NewServer.arm.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (.gen ⟨inferInstance, inferInstance, inferInstance⟩ L γph γt kr
          (memberCrash.memberKbOf (memberIdD d i) KeepB) (memberCrash.memberKbcOf (memberIdD d i) KeepBc))
        (.fresh ctxs))
    (hNSC : ∀ (L : GooseLocalGS etcdDistGF) (γph γt : GName) (kr : SrvKeepKey etcdDistGF) (w : DirImage),
      NewServer.armE.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (.gen ⟨inferInstance, inferInstance, inferInstance⟩ L γph γt kr
          (memberCrash.memberKbOf (memberIdD d i) KeepB) (memberCrash.memberKbcOf (memberIdD d i) KeepBc))
        (.crashed w))
    (hBK : ∀ L : GooseLocalGS etcdDistGF, ∀ [MemStorReg etcdDistGF],
      _root_.Perennial.EtcdGrove.bootstrap.firstK.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hCrashC : ∀ L : GooseLocalGS etcdDistGF, ∀ [MemStorReg etcdDistGF],
      bootstrap.specCrashContract (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    -- (#99 boot9, as `member_crash_boot`) the #99 premises, bundled: on the #99 branches until `corruptLinks_law_holds`
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF)) :
    MemberDiskI.Laws (I_slotD c d boot i KeepB KeepBc) c d boot i (wt := true) where
  first := I_slot_first c d boot i KeepB KeepBc hFirst
  boot := I_slot_boot c d boot i KeepB KeepBc hok.1 hok.2.2 wp_MarshalBoot
  crash := I_slot_crash c d boot i KeepB KeepBc hcrash
  restCrash := I_slot_restCrash c d boot i KeepB KeepBc hcrash
  newServer := I_slot_newServer c d boot i KeepB KeepBc hok.1 hok.2.1 Hd Hcls hok.2.2 Henv Hfips hb hNSF hNSC hBK
    hCrashC hCL

/-- **`I_slot`'s boot-only laws** (#99 boot9): `I_slot_laws`'s (1), (2), (3), (5), and (4) without `wal.Exist`
(`I_slot_newServer0`, over `NewServer.arm.law` at both cases). -/
theorem I_slot_lawsB0 [HasExt reflectExt] (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (KeepB KeepBc : GooseLocalGS etcdDistGF → SrvKN etcdDistGF → IProp etcdDistGF)
    (hok : MemberDiskI.StartOk c d boot)
    (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (Henv : EtcdEnv d) (Hfips : crypto.fips140.GodebugFips140Off)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hFirst : memberFirst_of_share.law c d boot i)
    (hcrash : slotCrashLaw c d boot i KeepB KeepBc)
    (wp_MarshalBoot : ∀ L : GooseLocalGS etcdDistGF,
      proto.MarshalBootConfChange.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hNSF : ∀ (L : GooseLocalGS etcdDistGF) (γph γt : GName) (kr : SrvKeepKey etcdDistGF) (ctxs : List (List w8)),
      NewServer.arm.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (.gen ⟨inferInstance, inferInstance, inferInstance⟩ L γph γt kr
          (memberCrash.memberKbOf (memberIdD d i) KeepB) (memberCrash.memberKbcOf (memberIdD d i) KeepBc))
        (.fresh ctxs))
    (hNSC : ∀ (L : GooseLocalGS etcdDistGF) (γph γt : GName) (kr : SrvKeepKey etcdDistGF) (w : DirImage),
      NewServer.arm.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (.gen ⟨inferInstance, inferInstance, inferInstance⟩ L γph γt kr
          (memberCrash.memberKbOf (memberIdD d i) KeepB) (memberCrash.memberKbcOf (memberIdD d i) KeepBc))
        (.crashed w))
    (hBK : ∀ L : GooseLocalGS etcdDistGF, ∀ [MemStorReg etcdDistGF],
      _root_.Perennial.EtcdGrove.bootstrap.firstK.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hCrashC : ∀ L : GooseLocalGS etcdDistGF, ∀ [MemStorReg etcdDistGF],
      bootstrap.specCrashContract (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF)) :
    MemberDiskI.LawsB0 (I_slotD c d boot i KeepB KeepBc) c d boot i where
  first := I_slot_first c d boot i KeepB KeepBc hFirst
  boot := I_slot_boot c d boot i KeepB KeepBc hok.1 hok.2.2 wp_MarshalBoot
  crash := I_slot_crash c d boot i KeepB KeepBc hcrash
  restCrash := I_slot_restCrash c d boot i KeepB KeepBc hcrash
  newServer0 := I_slot_newServer0 c d boot i KeepB KeepBc hok.1 hok.2.1 Hd Hcls hok.2.2 Henv Hfips hb hNSF hNSC hBK
    hCrashC hCL

end laws


/-! ## The bridge back to theorem A -/

section bridge

open Iris.ProgramLogic Robustness Net etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdFsSemOk

set_option maxHeartbeats 1600000 in
/-- **The bridge: theorem A from `etcdBootCOff_R` at `I_slot`** (theorem A's statement, `etcdBootCOff_holds`'s, word
for word): its hypotheses are what `I_slot_laws` takes of today's pieces. `hcrash` is A's own (P6 from `hF0e`, `hR` and
the proved F/FTP/backend laws); (1) from the proved `memberFirst_of_share_law_holds`; (2) over lean's
`wp_MarshalBootConfChange`; (4) over `hNSF`, `hNSC`, `hBK`, `hCrashC` and A's `Hd`, `Hcls`, `Hfips`, `Hp`'s `EtcdEnv`. -/
theorem etcdBootCOff_viaSlot [HasExt reflectExt] [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) (hlegacy : d.NoMaint) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (σs σc σn : List state) (Hp : BootPremises d σs σc σn) (Hfips : crypto.fips140.GodebugFips140Off)
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") (hhost : netutil.GetDefaultHost.law) :
    letI := etcdNetExtsCrashInterpD4b
    ∀ [G : GooseGlobalGS .hasLC etcdDistGF], receiptBound etcdDistGF ≤ etcdSteps →
    (∀ [π : NetProtoGS] (boot : List LogEntry) (c : ClusterNames) (i : Nat),
      memberCrash.memberFirstCrashF0e.law (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
        (bkImage.KeepB (G := G)) (bkImage.KeepBc (G := G)) etcdCQ) →
    (∀ [π : NetProtoGS] (boot : List LogEntry) (c : ClusterNames) (i : Nat),
      memberCrash.memberFirstCrashR.law (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
        (bkImage.KeepB (G := G)) (bkImage.KeepBc (G := G)) etcdCQ) →
    (∀ [π : NetProtoGS] (i : Nat) (L : GooseLocalGS etcdDistGF) (γph γt : GName) (kr : SrvKeepKey etcdDistGF)
        (ctxs : List (List w8)),
      NewServer.arm.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (.gen ⟨inferInstance, inferInstance, inferInstance⟩ L γph γt kr
          (memberCrash.memberKbOf (memberIdD d i) (bkImage.KeepB (G := G)))
          (memberCrash.memberKbcOf (memberIdD d i) (bkImage.KeepBc (G := G))))
        (.fresh ctxs)) →
    (∀ [π : NetProtoGS] (i : Nat) (L : GooseLocalGS etcdDistGF) (γph γt : GName) (kr : SrvKeepKey etcdDistGF)
        (w : DirImage),
      NewServer.armE.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (.gen ⟨inferInstance, inferInstance, inferInstance⟩ L γph γt kr
          (memberCrash.memberKbOf (memberIdD d i) (bkImage.KeepB (G := G)))
          (memberCrash.memberKbcOf (memberIdD d i) (bkImage.KeepBc (G := G))))
        (.crashed w)) →
    (∀ [π : NetProtoGS] (L : GooseLocalGS etcdDistGF),
      Serve_dist.specCanonOffNone (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) →
    (∀ (L : GooseLocalGS etcdDistGF), ∀ [MemStorReg etcdDistGF],
      bootstrap.specCrashContract (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) →
    (∀ [π : NetProtoGS] (L : GooseLocalGS etcdDistGF), ∀ [MemStorReg etcdDistGF],
      bootstrap.firstK.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) →
    -- (#99 boot9, as `etcdBootCOff_holds`) the #99 premises, bundled: on the #99 branches until `corruptLinks_law_holds`
    (∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF)) →
    -- (mainarm, 2026-12-28) each member's other arm, etcd's own main, over this realization (`EtcdMainArm.lean`): open
    (∀ [π : NetProtoGS] (boot : List LogEntry) (c : ClusterNames) (i : Nat), Robust.MemberDiskI.StartOk c d boot →
      Robust.EtcdMainArm (I_slotD c d boot i (bkImage.KeepB (G := G)) (bkImage.KeepBc (G := G))) c d (d.withClientPlan d) boot i none (memberAddrD c d i)) →
      ⊢ ([∗list] a ∈ d.addrs, Net.addrUnset a) ={⊤}=∗
        ∃ (Pc : Nat → GooseLocalGS etcdDistGF → IProp etcdDistGF) (Ps : Nat → IProp etcdDistGF),
          ⌜∀ (i : Nat) (m : Expr × state), (servers d σs)[i]? = some m →
            Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
              m.1 (extLocal Fs.fsExt m.2.world).env (Pc i)⌝ ∗
          ⌜∀ (j : Nat) (m : Expr × state), (clients d σc ++ nodeMachines d σn)[j]? = some m →
            Net.DistBootWpSLT etcdThreads 0 etcdSteps m.1 m.2 (Ps j)⌝ ∗
          ([∗list] i ↦ m ∈ servers d σs, ∀ L : GooseLocalGS etcdDistGF,
            ⌜L.goose_go_local_context = lctx⌝ -∗
            ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
            Net.fsStartResG L (extLocal Fs.fsExt m.2.world) -∗
            ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L) ∗
          [∗list] j ↦ _m ∈ clients d σc ++ nodeMachines d σn, Ps j := by
  intro G hb hF0e hR hNSF hNSC hServe hCrashC hBK hCL hEM
  have Henv : EtcdEnv d := by obtain ⟨_, _, Henv, -⟩ := id Hp; exact Henv
  have hrb62 : ReceiptBoundLe etcdDistGF (2 ^ 62) := ⟨by unfold etcdSteps at hb; omega⟩
  have hcrash : ∀ [π : NetProtoGS] (boot : List LogEntry) (c : ClusterNames) (i : Nat),
      memberGen_crash.law (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
        (memberCrash.memberKeepS (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
          (memberCrash.memberKeepFOf (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
            (bkImage.KeepB (G := G)) (bkImage.KeepBc (G := G)))
          (bkImage.KeepB (G := G)) (bkImage.KeepBc (G := G)))
        etcdCQ := fun boot c i =>
    have hS := memberCrash.memberFirstCrash_split _ _ _ _ _ etcdCQ
      (memberCrash.memberFirstCrashF_law_holds _ _ _ _ _ etcdCQ (fun _ _ h => h.2) (fun _ _ h => h.1)
        (bkImage.memberBackend_law_KeepB _ _) bkImage.memberBackendF_law_KeepB
        (memberCrash.memberFirstCrashF0_law_holds _ _ _ _ _ etcdCQ (fun _ _ h => h.2) (fun _ _ h => h.1) rfl hrb62
          (hF0e boot c i))
        (memberCrash.memberFirstCrashFTP_law_holds _ _ _ _ etcdCQ (fun _ _ h => h.2) (fun _ _ h => h.1) rfl hrb62
          bkImage.memberBackendF_law_KeepB)) (hR boot c i)
    memberCrash.memberGenS_crash_law_holds _ _ _ _ _ _ etcdCQ (fun _ _ h => h.2) (fun _ _ h => h.1) hS.1 hS.2
      (bkImage.memberBackend_law_KeepB _ _) (bkImage.memberBackend_law_KeepBc _ _)
  exact etcdBootCOff_R d Hd hlegacy Hcls σs σc σn Hp Hfips Hmux hhost hb
    (fun _ boot c i => I_slotD c d boot i (bkImage.KeepB (G := G)) (bkImage.KeepBc (G := G)))
    (fun boot c i hok => I_slot_laws c d boot i _ _ hok Hd Hcls Henv Hfips hb
      (memberFirst_of_share_law_holds Hd Hcls.1 hb c boot i) (hcrash boot c i)
      (fun L => _root_.Perennial.EtcdGrove.proto.wp_MarshalBootConfChange (hG := ⟨G, atCtx L⟩))
      (hNSF i) (hNSC i) (fun L => hBK L) hCrashC hCL)
    hServe hCL hEM

end bridge

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
