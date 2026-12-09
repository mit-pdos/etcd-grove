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
  laws. (2) `boot` and (4) `newServer`: `sorry`, slot- and code-level, each with what of today's discharges it (below).
* `etcdBootCOff_viaSlot`: theorem A's statement, proved by `etcdBootCOff_R` at `I_slot` and `I_slot_laws` (so A's
  hypotheses are exactly what the interface's laws need of today's slot, plus the two `sorry`s).

Findings (R1-R4) are in `SCAFFOLD.md`'s section "Item 6".
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.ThmA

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

/-- **A first start's protocol state**: raft's initial durable state, the vacancy, the snapshot map (empty) and the
registry (empty, at `γm`). -/
def slotProtoF (C : MemberCl) (id : w64) (γm : GName) : IProp GF :=
  iprop(raftState C.γ.cl id RaftState.init ∗ nodeVacant C.γ.cl id ∗
    (∃ γd : GName, ⌜C.γ.snapLoc id = some γd⌝ ∗ ghostMapAuth γd 1 (∅ : GMap w64 Unit)) ∗
    ghostMapAuth γm 1 (∅ : GMap Loc MemStorNamesRec))

/-- `srvCrashImageAt`'s rows but raft's durable state, the vacancy and the registry (copied in its order). -/
def slotImgRest (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) (S : RaftState)
    (σ : StorContents) (i : w64) (A : List EntryModel) (D : backend.Data) (m : Membership) : IProp GF :=
  iprop(⌜ρ.rd.raft.raft = γ ∧ ρ.rd.kv.c0 = W64 0⌝ ∗ srvRLogLb ρ.rd.raft A ∗
    ⌜uint.Z i = uint.Z ρ.rd.raft.ai0 + A.length ∧
      (imageRestAt ρ.rd.kv γ.boot i (ρ.rd.raft.pre ++ A) D ∨
        (i = W64 0 ∧ D.lookup go!"alarm" = none ∧
          imageRestAt ρ.rd.kv γ.boot i (ρ.rd.raft.pre ++ A) (D.insert go!"alarm" ∅))) ∧
      imageStOk (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A)⌝ ∗
    (∃ u : Bool, mvcc.api.mvccImage D (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) u) ∗
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) ∗
    confAt γ.cl (uint.nat i) m ∗ confRowW γ.cl i D m ∗
    wal.crashImageR γ.cl S σ ∗
    (∃ Hs : WalHist, srvFilesCH dd id σ Hs D ∗ walDanglingValid γ.cl (γ.snapLoc id) Hs) ∗
    (∃ (γd γm : GName) (c : Nat),
      ⌜γ.snapLoc id = some γd⌝ ∗ snapRowB2 γ dd σ i γd c ∗
      snapDirKeep (config.snapDirOf dd) γd (srvImageM γ)
        (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗
      snapDirPre (config.snapDirOf dd) γd (srvImageM γ)
        (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗
      monoNatAuthOwn γm 1 c))

/-- **An image's disk** (`memberRestart` less proto's rows), at the registry name `γm` of the image's writer and the
WAL's records `σ`, backend data `D` and raft's durable state `S` of the abstract image: the restart's facts and the
image's rows but raft's durable state, the vacancy and the registry. -/
def slotDiskI (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) (γm : GName)
    (σ : StorContents) (D : backend.Data) (S : RaftState) : IProp GF :=
  iprop(∃ ρo : ReqNames, ⌜memberNmOk C.γk ρo⌝ ∗ etcdstart.memberRestartFacts { C.γ with reg := γm } ρo id ∗
    ∃ (i : w64) (A : List EntryModel) (m : Membership),
      slotImgRest { C.γ with reg := γm } ρo id cfg.DataDir' S σ i A D m)

/-- **An image's protocol state** (R1-slot ruling (a)): raft's durable state at the abstract image's `S`, the vacancy
and the registry (at `γm`). Not the snapshot map: at an image it is inside `snapDirKeep`'s invariant (R1-slot's
remaining half, `SCAFFOLD.md`). -/
def slotProtoI (C : MemberCl) (id : w64) (γm : GName) (S : RaftState) : IProp GF :=
  letI : MemStorReg GF := ⟨γm⟩
  iprop(raftState C.γ.cl id S ∗ nodeVacant C.γ.cl id ∗ ∃ M : GMap Loc MemStorNamesRec, memStorRegAuth M)

/-- The disk, by the abstract state's case: an image's at its records, data and raft state (its WAL metadata and
received images are left free, R2: the components fill them). -/
def slotDisk (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) (γm : GName) :
    MemberDur → IProp GF
  | .fresh => slotDiskF C cfg id
  | .image w => slotDiskI C cfg id γm w.σ w.D w.S

/-- The protocol state, by the abstract state's case. -/
def slotProto (C : MemberCl) (id : w64) (γm : GName) : MemberDur → IProp GF
  | .fresh => slotProtoF C id γm
  | .image w => slotProtoI C id γm w.S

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
theorem srvCrashImageAt_slot (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) (S : RaftState)
    (σ : StorContents) (i : w64) (A : List EntryModel) (D : backend.Data) (m : Membership)
    (M : GMap Loc MemStorNamesRec) :
    srvCrashImageAt (GF := GF) γ ρ id dd S σ i A D m M ⊢
      raftState γ.cl id S ∗ nodeVacant γ.cl id ∗ (letI : MemStorReg GF := ⟨γ.reg⟩; memStorRegAuth M) ∗
        slotImgRest γ ρ id dd S σ i A D m := by
  unfold srvCrashImageAt slotImgRest
  iintro ⟨Hnv, Hrs, Hp1, Hlb, Hp2, Hu, Hci, Hca, Hcw, Hwi, Hreg, Hfs, Hsn⟩
  iframe

theorem slot_srvCrashImageAt (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) (S : RaftState)
    (σ : StorContents) (i : w64) (A : List EntryModel) (D : backend.Data) (m : Membership)
    (M : GMap Loc MemStorNamesRec) :
    raftState γ.cl id S ∗ nodeVacant γ.cl id ∗ (letI : MemStorReg GF := ⟨γ.reg⟩; memStorRegAuth M) ∗
        slotImgRest γ ρ id dd S σ i A D m ⊢
      srvCrashImageAt (GF := GF) γ ρ id dd S σ i A D m M := by
  unfold srvCrashImageAt slotImgRest
  iintro ⟨Hrs, Hnv, Hreg, Hp1, Hlb, Hp2, Hu, Hci, Hca, Hcw, Hwi, Hfs, Hsn⟩
  iframe

/-- **`memberRestart` splits** into an image's disk and protocol state, at the image's registry name. -/
theorem memberRestart_slot (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) :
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

theorem slot_memberRestart (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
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
theorem memberGen_slot (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) :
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
    -- the image's WAL metadata and received images: left free (R2, the components fill them)
    iexists γm, MemberDur.image ⟨[], σ, D, ∅, S⟩
    simp only [slotDisk, slotProto]
    iframe

theorem slot_memberGen (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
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

/-- The directory state `NewServer` sees at an abstract state: a first start's at `.fresh`, at the cluster's peers'
contexts `ctxs` (C3: `bootstrap`'s first-start contract is at the cluster's contexts), a crash image's at an image. -/
def slotDirOf (ctxs : List (List w8)) : MemberDur → DirState → Prop
  | .fresh, .fresh cs => cs = ctxs
  | .image _, .crashed _ => True
  | _, _ => False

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

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdFsSemOk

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
theorem I_slot_first (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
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
theorem I_slot_restCrash (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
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
theorem I_slot_crash (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (KeepB KeepBc : GooseLocalGS etcdDistGF → SrvKN etcdDistGF → IProp etcdDistGF)
    (hcrash : slotCrashLaw c d boot i KeepB KeepBc) :
    MemberDiskI.crash.law (I_slotD c d boot i KeepB KeepBc) etcdCQ := by
  intro L L' V' γm hL hL'
  simp only [I_slotD, I_slot]
  iintro Hk Hlc #Hcr Hrest Hic Hosi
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

/-- **(2) boot: `sorry` (slot-level).** What discharges it, today's pieces in `member_crash_boot`'s `NewServer` step
(`MemberCrashBoot.lean`, the first arm and the restart arm): `slot_memberGen` back to `memberGen`, then P3's boot
`hboot` (`memberGen_boot_law_holds`, proved; its `bootMarshal` from `bootMarshal_of_spec` at `wp_MarshalBoot` and
the law's `isPkgInit proto`), then per arm: first
start, `memberBoot`'s rows, T3's one-shots, the backend open's token and file one-shot (`dghostVar_alloc`,
`token_alloc`), `srvKeepFirst_alloc` (2 credits), `idKeyFact_pfxOk` for `memberSlotIds`; restart, `srvCrashImage_splitK`
and `srvKeepRestart_alloc` (4 credits); in both, the rows left are `code`'s (`srvMemberDir (.gen …)` with the key
`srvKeyF ρ …`/`srvKeyR ρo γm D`, `srvReqIds_intro`, `MemberDir.kvMember_intro`). The masks: today's at
`⊤ \ ↑memberGenN`, here `⊤ \ ↑memberRobustN` (the components' namespaces are disjoint from both). -/
theorem I_slot_boot (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (KeepB KeepBc : GooseLocalGS etcdDistGF → SrvKN etcdDistGF → IProp etcdDistGF)
    (Hcok : memberClOk (memberClD c d boot))
    (hboot : ∀ L : GooseLocalGS etcdDistGF, memberGen_boot.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
      (memberClD c d boot) (memberCfgD d i) (memberIdD d i))
    (wp_MarshalBoot : ∀ L : GooseLocalGS etcdDistGF,
      proto.MarshalBootConfChange.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) :
    MemberDiskI.boot.law (I_slotD c d boot i KeepB KeepBc) (memberClD c d boot) (memberIdD d i) := by
  sorry

/-- **(4) newServer: `sorry` (code-level).** What discharges it, today's `NewServer` step past the slot's closing
(`member_crash_boot`, both arms): a fresh lessor name and its slot (`lessorSlot_allocH`), fresh auth names
(`auth.namesFresh_alloc`), `bootstrap`'s contract (first start: `bootPremiseDistK_of_firstK` from `hBK`; restart:
`hCrashC` with `crashLawFacts_dist`), `NewServer` by `hNSF` (`.fresh`) or `hNSC` (`.crashed`) at `code`'s custody,
and the post into `memberBuiltLK true` (`isServerBuiltC`, `srvStop.slot_intro`, `srvLeaseRd_of_srvInvAt`,
`srvMonitorsOff`). `Hγb` (the cluster's bootstrap log and rule) as today. -/
theorem I_slot_newServer (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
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
      bootstrap.specCrashContract (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) :
    MemberDiskI.newServer.law (I_slotD c d boot i KeepB KeepBc) c d boot i := by
  sorry

/-- **`I_slot`'s laws** from today's: (1), (3), (5) proved over `memberFirst_of_share.law` and the crash law; (2), (4)
the two `sorry`s above, over the hypotheses that discharge them. -/
theorem I_slot_laws (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (KeepB KeepBc : GooseLocalGS etcdDistGF → SrvKN etcdDistGF → IProp etcdDistGF)
    (hok : MemberDiskI.StartOk c d boot)
    (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (Henv : EtcdEnv d) (Hfips : crypto.fips140.GodebugFips140Off)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hFirst : memberFirst_of_share.law c d boot i)
    (hcrash : slotCrashLaw c d boot i KeepB KeepBc)
    (hboot : ∀ L : GooseLocalGS etcdDistGF, memberGen_boot.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
      (memberClD c d boot) (memberCfgD d i) (memberIdD d i))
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
      bootstrap.specCrashContract (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) :
    MemberDiskI.Laws (I_slotD c d boot i KeepB KeepBc) c d boot i where
  first := I_slot_first c d boot i KeepB KeepBc hFirst
  boot := I_slot_boot c d boot i KeepB KeepBc hok.1 hboot wp_MarshalBoot
  crash := I_slot_crash c d boot i KeepB KeepBc hcrash
  restCrash := I_slot_restCrash c d boot i KeepB KeepBc hcrash
  newServer := I_slot_newServer c d boot i KeepB KeepBc hok.1 hok.2.1 Hd Hcls hok.2.2 Henv Hfips hb hNSF hNSC hBK
    hCrashC

end laws


/-! ## The bridge back to theorem A -/

section bridge

open Iris.ProgramLogic Robustness Net etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdFsSemOk

set_option maxHeartbeats 1600000 in
/-- **The bridge: theorem A from `etcdBootCOff_R` at `I_slot`** (theorem A's statement, `etcdBootCOff_holds`'s, word
for word): its hypotheses are what `I_slot_laws` takes of today's pieces. `hcrash` is A's own (P6 from `hF0e`, `hR` and
the proved F/FTP/backend laws); (1) from the proved `memberFirst_of_share_law_holds`; (2) over the proved
`memberGen_boot_law_holds` and lean's `wp_MarshalBootConfChange`; (4) over `hNSF`, `hNSC`, `hBK`, `hCrashC`. -/
theorem etcdBootCOff_viaSlot [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (σs σc σn : List state) (Hp : BootPremises d σs σc σn) (Hfips : crypto.fips140.GodebugFips140Off)
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") :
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
      NewServer.arm.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (.gen ⟨inferInstance, inferInstance, inferInstance⟩ L γph γt kr
          (memberCrash.memberKbOf (memberIdD d i) (bkImage.KeepB (G := G)))
          (memberCrash.memberKbcOf (memberIdD d i) (bkImage.KeepBc (G := G))))
        (.crashed w)) →
    (∀ [π : NetProtoGS] (L : GooseLocalGS etcdDistGF),
      Serve_dist.specCanon (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) →
    (∀ (L : GooseLocalGS etcdDistGF), ∀ [MemStorReg etcdDistGF],
      bootstrap.specCrashContract (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) →
    (∀ [π : NetProtoGS] (L : GooseLocalGS etcdDistGF), ∀ [MemStorReg etcdDistGF],
      bootstrap.firstK.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) →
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
  intro G hb hF0e hR hNSF hNSC hServe hCrashC hBK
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
  exact etcdBootCOff_R d Hd Hcls σs σc σn Hp Hfips Hmux hb
    (fun _ boot c i => I_slotD c d boot i (bkImage.KeepB (G := G)) (bkImage.KeepBc (G := G)))
    (fun boot c i hok => I_slot_laws c d boot i _ _ hok Hd Hcls Henv Hfips hb
      (memberFirst_of_share_law_holds Hd Hcls.1 hb c boot i) (hcrash boot c i)
      (fun L => memberGen_boot_law_holds (hG := ⟨G, atCtx L⟩) _ _ _)
      (fun L => _root_.Perennial.EtcdGrove.proto.wp_MarshalBootConfChange (hG := ⟨G, atCtx L⟩))
      (hNSF i) (hNSC i) (fun L => hBK L) hCrashC)
    hServe

end bridge

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
