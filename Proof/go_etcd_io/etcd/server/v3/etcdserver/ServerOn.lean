/-
**The server's construction in either auth mode** (the auth plan's E2w, 2026-10-26;
`notes/decisions.md`, "E2w of the auth plan"). `NewServer.specM on` (E2k) took the KV invariant
`kvInvOff`, whose start chain has the auth layer off, beside a premise putting it on: its
precondition was unsatisfiable at `on = true` (`KVChainOff.lean`, E2p). Here are the mode-indexed
counterparts of what `NewServer`'s proof hands its KV invariant to, so the spec can take
`kvInv` (the mode-`on` invariant `kvInv`, E2q, at `on = true`) instead:

- `srvAuthSt0`: the auth state the mode-`on` KV model starts from, the store's latest at the
  server's start (`newAuthStore_boot`'s history `[bootState, bump bootState]`, E2e).
- `logShapeM`, `srvCM`, `srvErM`: the raft environment's committed-log clause (`srvC`) with the
  mode's shapes (`logShapeOn` admits the admitted admin requests); `clusterWorkloadOkM`, from
  `kvInv` (`clusterWorkloadOkM_of`), and the raft wrapper's discharge (`rnEnvOk_of_clusterM`).
- `kvCertInv`, `srvKVInvsU`, `srvReqBuiltM`, `srvBuiltG`: the built part's rows that hold the
  KV invariant or the certificates' invariant, with the mode's.
- `kvInvOn_alloc_boot`: the mode-`on` invariant allocated at the bootstrap log, as
  `kvInv_alloc_boot` allocates `kvInvOff`: `NewServer.specM true`'s precondition is satisfiable.

**Additive.** At `on = false` every one of them is today's by definition (`srvCM_false`,
`srvErM_false`, `srvBuiltG_false`, ...: the match reduces), so `NewServer.spec` and every mode-off
statement keep their text; nothing here changes `kvInvOff`, `srvBuilt`, `srvReqBuilt`, `srvKVInvsOff`,
`srvC` or `srvEr`. The server's run in the mode `on` (`start`, the apply thread over
`srvKVInvs`, the proposers' updates at commit) is not here: it consumes `srvBuiltG`.

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ServerOnDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVApplyOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVModelM
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuildGap
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuildAlloc
public import Proof.go_etcd_io.etcd.server.v3.auth.Boot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.BaseAuth
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StoreLatest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthReqDerive
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyFnKVL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyFnAdminL

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3



section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **The server's `E.C` in the auth mode `on`** (`srvC` with the mode's shapes). -/
def srvCM (ρ : ReqNames) (E : apply.AEnv GF) (ai₀ c₀ : w64) (x₀ : apply.ApplyKV)
    (L : List EntryModel) : IProp GF :=
  iprop(⌜srvIdxOk ai₀ L ∧ logShapeM ρ.kv.lm L ∧ logPutsOk L⌝ ∗ batchWaitOk ρ E L ∗
    srvRLogLb ρ.raft L)

instance srvCM_persistent (ρ : ReqNames) (E : apply.AEnv GF) (ai₀ c₀ : w64)
    (x₀ : apply.ApplyKV) (L : List EntryModel) :
    Persistent (srvCM (GF := GF) ρ E ai₀ c₀ x₀ L) := by
  unfold srvCM; infer_instance

/-- **The server's raft environment in the auth mode `on`** (`srvEr` with `srvCM`). -/
def srvErM (ρ : ReqNames) (E : apply.AEnv GF) (ai₀ c₀ : w64) (x₀ : apply.ApplyKV)
    (id : w64) (S ST : IProp GF) : RNEnv GF :=
  ⟨srvCM ρ E ai₀ c₀ x₀, fun m => iprop(srvMsgNet ρ.raft.raft id m ∗ srvMsgNoSnap m),
    iprop(True), ρ.rd, srvRQ ρ.rd.raft, S, ST⟩

/-- **The cluster's workload in the auth mode `on`** (`clusterWorkloadOk` with the mode's
shapes). -/
def clusterWorkloadOkM (ρ : ReqNames) (E : apply.AEnv GF) : IProp GF :=
  iprop(□ ∀ L : List EntryModel, srvRLogLb ρ.raft L ={⊤}=∗ ⌜logShapeM ρ.kv.lm L ∧ logPutsOk L⌝ ∗
    batchWaitOk ρ E L)

instance clusterWorkloadOkM_persistent (ρ : ReqNames) (E : apply.AEnv GF) :
    Persistent (clusterWorkloadOkM (GF := GF) ρ E) := by
  unfold clusterWorkloadOkM; infer_instance

/-- **`isServerReq`'s fields but `w` and `done`, in the auth mode `on`** (`srvReqBuilt` with the
mode's KV invariant, `kvInv`, from `srvAuthSt0`). -/
def srvReqBuiltM (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (v : ReqFields) :
    IProp GF :=
  iprop(structFieldRef EtcdServer go!"reqIDGen" s ↦□ v.gen ∗ idGen ρ.ids v.gen (srvFloorFact E) ∗
    srvRaftNode s ρ.raft ∗
    srvCfgFieldAddr s go!"MaxRequestBytes" ↦□ v.maxReq ∗
    srvCfgFieldAddr s go!"ServerFeatureGate" ↦□ v.fg ∗ isFeatureGate v.fg ∗
    srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ v.cca ∗
    srvCfgFieldAddr s go!"ElectionTicks" ↦□ v.electionTicks ∗
    srvCfgFieldAddr s go!"TickMs" ↦□ v.tickMs ∗
    -- (auth-schema-fix S1 option A) the store's request side once the token provider is ready
    -- (`start` fires it, `srvTpPend_fire`)
    structFieldRef EtcdServer go!"authStore" s ↦□ v.auth ∗
    □ (auth.tpReady E.authMode -∗ isReqAuth v.auth E.RD) ∗
    structFieldRef EtcdServer go!"memberID" s ↦□ v.memberID ∗
    srvAtomicU64 (structFieldRef EtcdServer go!"lead" s) ∗
    structFieldRef EtcdServer go!"cluster" s ↦□ v.cluster ∗
    structFieldRef raftNodeConfig go!"transport"
      (structFieldRef raftNode go!"raftNodeConfig" (structFieldRef EtcdServer go!"r" s)) ↦□ v.tr ∗
    srvPeersOk ρ.raft.raft v.cluster v.cid v.tr ∗
    srvMintInv ρ ∗ kvInv ρ.raft ρ.kv ∗
    -- (#90 R2, approved coordinator-E #84 7645143748) the member's tie to the cluster's KV-names pin
    srvKvTie ρ.raft.raft ρ.kv ∗ ⌜structFieldRef EtcdServer go!"Cfg" s ≠ null ∧
      v3rpc.etcdMaxRequestBytesOk (uint.nat v.maxReq)⌝)

instance srvReqBuiltM_persistent (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (v : ReqFields) : Persistent (srvReqBuiltM (GF := GF) s E ρ v) := by
  unfold srvReqBuiltM; infer_instance

/-- **`applyBuiltNA` in the auth mode `on`** (the auth plan's E3c): the apply thread's auth
resource at the store's start state (`srvAuthApplyResB` at `srvAuthSt0`, the latest state of the
store's history `[bootState, bump bootState]`), what ties the apply thread's auth state to the
model's from the start (`applyBuiltOn`); and (C1's A1) the rights to issue tokens at the
consistent index (`srvTokRights`). -/
def applyBuiltNAOn (s : Loc) (γ : ApplyNames) (ci : Loc) (b : GoInterface) (E : apply.AEnv GF)
    (γr : ReadNames) (ai₀ c₀ : w64) (x₀ : apply.ApplyKV) (lw : GName) : IProp GF :=
  iprop(∃ (st₀ : ApplyState) (a t : w64) (f : Bool),
    applyThread γ st₀ ∗ ⌜loopOkL γ st₀ ai₀ ∧ c₀ = ciEff γ st₀.k⌝ ∗ applyBackend γ ci b ∗
    ciApplying ci a t ∗
    -- (keepfix (c), R3) the apply thread's mirror of the raft term field: 0 on a first start
    ciRaftTerm γ.ci (W64 0) ∗
    srvLgReader s ∗ srvBemuReaderAt s E.γbe E.γlv ∗ mvcc.api.mvccReaders E.γ 1 ∗
    srvBeOwn s E lw ∗ revAuth E x₀.log ∗ srvAuthApplyResB s E srvAuthSt0 ∗
    -- (2026-11-04, the lease-expiry plan's step 2) the lessor's range deleter (`mvcc.New`'s; the
    -- merge of `lean`, 2026-11-06: `lease.rdAt` restated over the API's deleter)
    (∃ rd : GoFunc, lease.rdOwn (mvcc.api.mvccLeases E.γ) rd ∗ mvcc.api.mvccDeleter rd E.γ) ∗
    srvAppliedOwn γr ai₀ ∗ appliedLogAt γr ai₀ x₀.log ∗ kvRun γr ai₀ c₀ [] x₀ ∗ srvRest E γr [] ∗
    srvApRes s γr [] ∗ srvForceSnapAddr s ↦ f ∗ srvTokRights E (ciEff γ st₀.k))

/-- **`applyBuiltNA` in the auth mode `on`**: `applyBuiltNA` at `on = false` (by definition),
`applyBuiltNAOn` at `on = true`. -/
def applyBuiltNAM (s : Loc) (γ : ApplyNames) (ci : Loc) (b : GoInterface)
    (E : apply.AEnv GF) (γr : ReadNames) (ai₀ c₀ : w64) (x₀ : apply.ApplyKV) (lw : GName) : IProp GF :=
  applyBuiltNAOn s γ ci b E γr ai₀ c₀ x₀ lw

/-- **The built part's uber-applier row in the auth mode `on`** (E3k): `srvBuilt`'s at `false`
(by definition), with the base applier's auth layer (`srvUberBase`) at `true`. -/
def srvUberRowM (s : Loc) (E : apply.AEnv GF) (x₀ : apply.ApplyKV) (γA : ApplyNames) (lw : GName) : IProp GF :=
  iprop(∃ ua : GoInterface, srvUberApplyAddr s ↦ ua ∗ srvUberBase s ua E (srvApi.srvChan γA lw) ∗
      apply.applierFor ua E (srvApi.srvChan γA lw) ∗ srvApplyKVW E (srvApi.srvChan γA lw) ua x₀)

/-- **The built part in the auth mode `on`** (`srvBuilt` with `srvReqBuiltM`, `srvKVInvsU` and
`srvCM`; the other rows `srvBuilt`'s). -/
def srvBuiltG (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s)) (NX : Prop := lease.leasesNoExpiry) : IProp GF :=
  iprop("#Hci" ∷ isServerCI s γ ci γr.raft.raft.cl TRow.triv (srvLink γr.raft.raft ρ.lw) ∗
    "#Hlp" ∷ srvLatePub ρ.lw γr E ∗
    "#Hfb" ∷ (∃ v : SrvFields, srvFieldsBuiltNA s γ ci γr.raft.raft.cl TM E γr ρ.lw v NX) ∗
    "#Hreqb" ∷ (∃ v : ReqFields, srvReqBuiltM s E ρ v) ∗
    "#Hrdb" ∷ (∃ v : ReadFields, srvReadBuiltNK s E v) ∗
    "#Hrunb" ∷ (∃ v : RunFields, srvRunBuilt s v) ∗
    -- (M2, S4) the compactor's run, once (`start` spends it)
    "Hcrun" ∷ (∃ c : GoInterface, srvCompactorAddr s ↦□ c ∗ compactorRun s E c) ∗
    "#Hsab" ∷ srvApplyAllBuilt s γr ∗
    "#Hai" ∷ srvAppliedInvM s E γr ∗
    "#Hkvi" ∷ srvKVInvsU s E γr ∗
    "#Hti" ∷ inv srvN (∃ t : w64, sync.atomic.ownUint64 (srvTermAddr s) (DFrac.own 1) t) ∗
    "#Hci'" ∷ srvCommittedInv s γr ∗
    "#Hrn" ∷ isRaftNode Er γn (srvRAddr s) ∗
    "%HEr" ∷ ⌜Er.C = srvCM ρ E ai₀ c₀ x₀ ∧ Er.γr = γr ∧
      (uint.Z c₀ ≤ uint.Z ai₀ ∧ γn.pre = [] ∧ ai₀ = W64 0) ∧
      -- (R2d'a A6, DRAFT) a first start: the restart point's backend log `γn.a0` empty; (keepfix (c)
      -- step 1, T2, 2026-11-28) and its start term `0` (`StartNode`'s)
      γn.a0 = [] ∧ γn.t0 = W64 0⌝ ∗
    -- (2026-10-30, the repair) the apply side's half of the node's running token
    "Hrunh" ∷ (letI := srvStor (GF := GF) γn.node; nodeRunning γn.nl γn.node.cl srvClusterN (1 : Qp).half) ∗
    -- (2026-10-31) the WAL's open token: the apply side's half (its disk snapshot's `SaveSnap`, which
    -- `run` gives the raft loop with `raftNode.stop`) and the loop's (`raftNode.start`'s); the disk
    -- cooperating (`storage.diskOk`, `NewServer`'s premise)
    "Hwth" ∷ rnWalTokA γn (srvRAddr s) (1 : Qp).half ∗ "Hwtl" ∷ LW ∗
    "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
    -- (2026-11-02, the lease-grant plan's D2) in a cluster that grants leases, the open
    -- cases (`srvGrantOpen`, `NewServer`'s precondition); (2026-11-04, the lease-expiry plan's
    -- Part C) as the lease subsystem's sealed premise at some mode (`lease.runCfg`)
    "%Hslg" ∷ ⌜∃ m : lease.Mode, lease.runCfg (GF := GF) γr.kv.lm m NX⌝ ∗
    "%Hρrd" ∷ ⌜ρ.rd = γr⌝ ∗
    -- (J8b, 2026-11-01) the server's member id is the raft node's (`srvBuilt`'s)
    "#Hmid" ∷ srvMemberIDAddr s ↦□ γn.id ∗
    -- (2026-11-02, the cluster-rows stage) the member id a voter (the monitors' permission,
    -- `srvMonitorPermitM_of`: its attribute requests name it)
    "%Hmidc" ∷ ⌜γn.id ∈ γr.raft.raft.cfg⌝ ∗
    -- (J8b, 2026-11-01) the meta reads of the backends a snapshot opens (`bootOk`'s `#HmetaSnap`)
    "#HmetaSnap" ∷ srvMetaSnap γr.raft.raft.cl γ ∗
    "Hloop" ∷ rnLoopTok γn [] ∗ "Hsend" ∷ Er.S ∗ "Happly" ∷ rnApplyTok γn [] ∗ "Hrdone" ∷ rnWorkerStartTok γn (srvRAddr s) ∗
    "#Hcci" ∷ context.isClosedchanInit ∗
    "#Hwci" ∷ waitClosecInit ∗
    "Hw" ∷ (∃ w : GoInterface, srvWAddr s ↦ w) ∗
    "Haw" ∷ (∃ aw : GoInterface, srvApplyWaitAddr s ↦ aw) ∗
    -- (auth-schema-fix S1 option A) the right to fire the token provider's readiness
    "Htpp" ∷ srvTpPend s E.authMode ∗
    "Hdone" ∷ (∃ c : Loc, srvDoneAddr s ↦ c) ∗
    "Hstop" ∷ (∃ c : Loc, srvStopAddr s ↦ c) ∗
    "Hstopping" ∷ (∃ c : Loc, srvStoppingAddr s ↦ c) ∗
    "Hctx" ∷ (∃ c : GoInterface, srvCtxAddr s ↦ c) ∗
    "Hcancel" ∷ (∃ c : GoFunc, srvCancelAddr s ↦ c) ∗
    "Hread" ∷ (∃ r : Loc, srvReadAddr s ↦ r) ∗
    "Hlc" ∷ ((∃ n : Loc, srvLeaderChangedAddr s ↦ n) ∗ srvLeaseStartOwn s) ∗
    "Hsc" ∷ (∃ n : w64, srvSnapCountAddr s ↦ n) ∗
    -- (auth-lease S4, 2026-11-16, L1 option 1) in the cluster's no-snapshot mode at least the
    -- receipts' bound (`isServerApplyAll`'s, `compactRaftLog` at index `1`)
    "Hscu" ∷ (∃ n : w64, srvSnapCatchUpAddr s ↦ n ∗
      ⌜clusterNoSnap γr.raft.raft.cl → receiptBound GF ≤ uint.Z n⌝) ∗
    "Hwg" ∷ srvWgAddr s ↦ (zero_val sync.WaitGroup) ∗
    "HwgMu" ∷ srvWgMuAddr s ↦ (zero_val sync.RWMutex) ∗
    "Hcomm" ∷ (∃ c : w64, srvCommittedOwn γr c) ∗
    "Hnot" ∷ (∃ x : Loc × NeedNames, ghostVar γr.notifier 1 x) ∗
    "Happ" ∷ applyBuiltNAM s γ ci b E γr ai₀ c₀ x₀ ρ.lw ∗
    "Hlr" ∷ srvLgReader s ∗
    "Hlrl" ∷ srvLgReader s ∗
    "Hfcr" ∷ (∃ n : Loc, srvFirstCommitAddr s ↦□ n ∗ notifyReader n) ∗
    "#Hkv" ∷ (∃ kv : GoInterface, srvKVAddr s ↦□ kv ∗ □ mvcc.api.isMvcc kv E.γ ∗ ⌜kv = E.kv⌝) ∗
    "HWB" ∷ srvWTBudget E ∗
    "#HNR" ∷ □ (|==> idCred ρ.ids 1) ∗
    "#Hcv" ∷ clusterVersionOk s ∗
    -- (the backend-auth-split stage, 2026-11-02) within the backend's pool of readers (`2 ^ 28`;
    -- until then `2 ^ 31`, `GoAttach`'s)
    "%Hbound" ∷ ⌜threadBound GF ≤ backend.rdPoolN⌝ ∗
    -- (revoke-open, 2026-11-06) what `NewServer` built for the revocation
    "#Hrvkb" ∷ srvRevokeBuilt s E ∗
    "Hua" ∷ srvUberRowM s E x₀ γ ρ.lw ∗
    "Hwtok" ∷ idWaitTok ρ.ids ∗
    -- (2026-10-26, D22 J1a) what the snapshot path takes of the construction (`SnapRO.lean`)
    "Hsnapb" ∷ srvSnapBoot s ci E γr γ)

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **`applyBuiltNAM` from the mode-`on` row** (E3c): the mode-`on` row is the mode-off one with
the auth resource at its latest state, which the mode-off row forgets (`srvAuthApplyResAt_of_B`, `srvAuthApplyRes_of_At`). -/
theorem srvUberRowM_of_On (s : Loc) (E : apply.AEnv GF) (x₀ : apply.ApplyKV) :
    (∃ ua : GoInterface, srvUberApplyAddr s ↦ ua ∗ srvUberBase s ua E (srvApi.srvChan γA lw) ∗ apply.applierFor ua E (srvApi.srvChan γA lw) ∗
      srvApplyKVW E (srvApi.srvChan γA lw) ua x₀) ⊢ srvUberRowM (GF := GF) s E x₀ γA lw := by
  unfold srvUberRowM
  iintro H; iexact H

theorem applyBuiltNAM_of_On (s : Loc) (γ : ApplyNames) (ci : Loc) (b : GoInterface)
    (E : apply.AEnv GF) (γr : ReadNames) (ai₀ c₀ : w64) (x₀ : apply.ApplyKV) :
    applyBuiltNAOn (GF := GF) s γ ci b E γr ai₀ c₀ x₀ lw ⊢ applyBuiltNAM s γ ci b E γr ai₀ c₀ x₀ lw := by
  unfold applyBuiltNAM
  iintro H; iexact H

end lemmas

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **The indices' invariants at index `0`, the applied index's in the auth mode `on`**
(`srvIndices_alloc` with `srvAppliedInvM`, E3k): the start log is the mode's model of the empty
log either way (`kvModel γk [] = γk.log0`), so the allocation is `srvIndices_alloc`'s. -/
theorem srvIndices_allocM (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (Ec : CoPset)
    (hai : γr.raft.ai0 = W64 0) (c : w64) :
    ⊢ sync.atomic.ownUint64 (srvAppliedIndexAddr s) (DFrac.own 1) (W64 0) -∗
      sync.atomic.ownUint64 (srvCommittedIndexAddr s) (DFrac.own 1) (W64 0) -∗
      sync.atomic.ownUint64 (srvTermAddr s) (DFrac.own 1) (W64 0) -∗
      monoNatAuthOwn γr.applied 1 0 -∗ monoNatAuthOwn γr.committed 1 0 -∗
      ghostMapAuth γr.logs 1 (∅ : GMap w64 mvcc.Log) -∗ ghostVar γr.pend 1 false -∗
      srvApi.kvLogLb E.γs γr.kv.log0 -∗ srvRLogLb γr.raft [] -∗ appliedPubM E γr (W64 0) -∗
      dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c -∗
      lease.ltAncLb (mvcc.api.mvccLeases E.γ) [(0, uint.nat γr.raft.ai0, ([] : List w64))] ={Ec}=∗
      srvAppliedInvM s E γr ∗ srvAppliedOwn γr (W64 0) ∗ appliedLogAt γr (W64 0) γr.kv.log0 ∗
      srvCommittedInv s γr ∗ srvCommittedOwn γr (W64 0) ∗
      inv srvN (∃ t : w64, sync.atomic.ownUint64 (srvTermAddr s) (DFrac.own 1) t) := by
  iintro Hai Hci Hti Hap Hcm Hlogs Hpend #Hcert #HL #Hpub0 Hcl #HlLb
  have h0 : uint.nat (W64 0) = 0 := rfl
  -- (#90 S7b, pg34) T3′'s floor at `0`: the empty log claims `0`
  ihave Hfl := appliedFloor_init E γr (W64 0) c [] (by rw [hai]; simp) (by simp)
    (by have := kvClaim_le_length γr.kv [] (by simp); simp at this; word) $$ [Hcl]
  · iframe Hcl HL
    -- (#90 LT, B9) LT's mark at `0`: `NewLessor`'s first anchor, no lease at the start (`ltPsi_start`)
    iapply ltMarkIf_init E γr (W64 0) (uint.nat γr.raft.ai0) [] (by rw [hai]) (by simp [hai])
    iframe HlLb
    iapply ltPsi_start
    iexact HL
  icases buildMonoNatHalves γr.applied 0 $$ Hap with ⟨Hap1, Hap2⟩
  icases buildMonoNatHalves γr.committed 0 $$ Hcm with ⟨Hcm1, Hcm2⟩
  icases buildGhostVarHalves γr.pend false $$ Hpend with ⟨Hp1, Hp2⟩
  imod ghost_map_insert_persist (W64 0) γr.kv.log0 (GMap.lookup_empty _) $$ Hlogs with ⟨Hlogs, #Hlog0⟩
  imod inv_alloc srvN Ec (iprop(∃ t : w64,
      sync.atomic.ownUint64 (srvTermAddr s) (DFrac.own 1) t)) $$ [Hti] with #Hterm
  · inext; iexists W64 0; iexact Hti
  imod inv_alloc srvN Ec (iprop(∃ v : w64,
      sync.atomic.ownUint64 (srvCommittedIndexAddr s) (DFrac.own 1) v ∗
      monoNatAuthOwn γr.committed (1 : Qp).half (uint.nat v) ∗
      (∃ L : List EntryModel, srvRLogLb γr.raft L ∗ ⌜uint.Z v ≤ uint.Z γr.raft.ai0 + L.length⌝)))
    $$ [Hci Hcm1] with #Hcinv
  · inext
    iexists W64 0
    rw [h0]
    iframe Hci Hcm1
    iexists []
    iframe HL
    ipureintro; rw [hai]; simp
  imod inv_alloc srvN Ec (srvAppliedBodyM s E γr)
    $$ [Hai Hap1 Hlogs Hp1 Hfl] with #Hainv
  · inext
    iunfold srvAppliedBodyM
    iexists W64 0, W64 0, γr.kv.log0, (∅ : GMap w64 mvcc.Log).insert (W64 0) γr.kv.log0, false
    rw [h0]
    iframe Hai Hap1 Hlogs Hp1 Hcert Hfl
    isplitr
    · ipureintro
      refine ⟨Int.le_refl _, ?_⟩
      constructor
      · intro k L' hk
        rw [GMap.lookup_insert_Some] at hk
        rcases hk with ⟨rfl, -⟩ | ⟨-, hk⟩
        · left; exact Int.le_refl _
        · simp at hk
      · intro k k' L1 L2 h1 h2 _
        rw [GMap.lookup_insert_Some] at h1 h2
        rcases h1 with ⟨-, rfl⟩ | ⟨-, h1⟩
        · rcases h2 with ⟨-, rfl⟩ | ⟨-, h2⟩
          · exact List.prefix_refl _
          · simp at h2
        · simp at h1
    isplitr
    · iunfold appliedLogAt; iexact Hlog0
    iapply (kvLogsPubM_iff E γr _ _).2
    iframe Hpub0
    iunfold kvLogsOkM
    iexists []
    iframe HL
    ipureintro
    intro k L' hk
    rw [GMap.lookup_insert_Some] at hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨-, hk⟩
    · refine ⟨[], List.prefix_refl _, ?_, by cases on <;> rfl⟩
      rw [hai]; simp
    · simp at hk
  imodintro
  unfold srvAppliedInvM srvCommittedInv srvAppliedOwn srvCommittedOwn
  iframe Hainv Hcinv Hterm
  rw [h0]
  iframe Hap2 Hp2 Hcm2
  iunfold appliedLogAt; iexact Hlog0


open Iris.ProofMode in

/-- `srvCM` does not read the environment's names but through `envAgree` (`srvC_agree`'s). -/
theorem srvCM_agree (ρ : ReqNames) (E E' : apply.AEnv GF) (ai₀ c₀ : w64)
    (x₀ : apply.ApplyKV) (_h : envAgree E E') :
    srvCM ρ E ai₀ c₀ x₀ = srvCM ρ E' ai₀ c₀ x₀ := by
  -- (the lease-grant plan's 2.6) the contract reads no name of `E` (`reqWaitNone`)
  rfl

/-- **The claims give a batch's ids** (`batchWaitOk_of_work`, from the conf changes' ids alone:
what both modes' shapes give, `logShapeM_cc`). -/
theorem batchWaitOk_of_claims (ρ : ReqNames) (E : apply.AEnv GF) (L : List EntryModel)
    (hcc : ∀ m ∈ L, m.typ ≠ W32 0 → ccIdOf m.data = W64 0)
    (hcl : ccLogOk ρ.raft.raft L)
    (ha : attrLogOk ρ.raft.raft.cfg L) :
    ⊢ ([∗list] m ∈ L, entryClaim ρ.ids m) -∗ idNoZero ρ.ids -∗ srvRLogLb ρ.raft L -∗
      batchWaitOk ρ E L := by
  iintro #Hcl #HNZ #HL
  iunfold batchWaitOk
  iintro !> %m %hm
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hm
  ihave #Hc := (BigSepL.bigSepL_lookup (Φ := fun _ m => entryClaim (GF := GF) ρ.ids m) hn) $$ Hcl
  unfold entryWaitOk
  split
  · rename_i ht
    isplitr
    · iintro %rq %id %hrq
      obtain ⟨hd, hdec, hid⟩ := hrq
      iunfold entryClaim at Hc
      icases Hc with (%hc | ⟨%rq', %id', %γf, %k, %hrq', #Hcl', #Hreg⟩)
      · exfalso; rcases hc with hc | hc
        · exact hc ht
        · exact hd hc
      · obtain ⟨hdec', hid'⟩ := hrq'
        rw [hdec] at hdec'
        cases hdec'
        rw [hid] at hid'
        cases hid'
        iexists γf, k
        iframe Hcl' Hreg
    · iexists L
      iframe HL
      ipureintro; exact ⟨hm, ha m hm⟩
  · rename_i ht
    have h0 := hcc m hm ht
    rw [h0]
    isplitr
    rotate_left
    · ipureintro; exact hcl m hm ht
    iunfold reqWaitNone
    iintro !> %d %rq %γf %F #Hc0 - -
    ihave #Hc0a := idClaimAny_of ρ.ids (W64 0) d γf $$ Hc0
    iapply idClaim_noZero ρ.ids d γf $$ HNZ Hc0a

/-- `srv_entry_transfer` for a committed log `A` with no empty `ConfChangeV2` (`srv_committed_noV2`):
`P` need not hold of one. -/
private theorem srv_entry_transfer_nv (ai₀ : w64) (A L : List EntryModel) (P : EntryModel → Prop)
    (hP : ∀ m m', m.toLE = m'.toLE → P m' → P m)
    (hfill : ∀ m : EntryModel, m.typ = W32 0 → m.data = [] → P m)
    (hA : srvIdxOkW ai₀ A) (h : opsOf (A.map EntryModel.toLE) <+: L.map EntryModel.toLE)
    (hL : ∀ m ∈ L, P m) (hnv : ∀ m ∈ A, ¬ (m.typ = W32 2 ∧ m.data = [])) :
    ∀ m ∈ A, P m := by
  have := srv_entry_transfer ai₀ A L (fun m => ¬ (m.typ = W32 2 ∧ m.data = []) → P m)
    (fun m m' he h' hn => by
      have h1 := congrArg LogEntry.type he
      have h2 := congrArg LogEntry.data he
      simp only [EntryModel.toLE] at h1 h2
      exact hP m m' he (h' (by rw [← h1, ← h2]; exact hn)))
    (fun m ht hd _ => hfill m ht hd) (fun m ht hd hn => absurd ⟨ht, hd⟩ hn) hA h
    (fun m hm _ => hL m hm)
  exact fun m hm => this m hm (hnv m hm)

/-- **The workload clause in the mode `on`** (`clusterWorkloadOk_of`'s, from `kvInv`). -/
theorem clusterWorkloadOkOn_of (ρ : ReqNames) (E : apply.AEnv GF) :
    kvInv (GF := GF) ρ.raft ρ.kv ∗ srvRaftLogInv ρ.raft ∗ idNoZero ρ.ids ⊢
      clusterWorkloadOkM ρ E := by
  iintro ⟨#Hkv, #Hr, #HNZ⟩
  iunfold clusterWorkloadOkM
  iintro !> %L #HL
  -- (2026-10-30, the repair) no empty `ConfChangeV2` committed (`srv_committed_noV2`)
  ihave #HLc : isCommittedLogLb ρ.raft.raft.cl (srvLE ρ.raft L) $$ []
  · iunfold srvRLogLb at HL; icases HL with ⟨#H, -⟩; iexact H
  imod (srv_committed_noV2 ρ.raft (srvLE ρ.raft L) ⊤ CoPset.subseteq_top CoPset.subseteq_top)
    $$ [] with %Hv2
  · iframe Hr HLc
  have hnv : ∀ m ∈ L, ¬ (m.typ = W32 2 ∧ m.data = []) := by
    rintro m hm ⟨ht, hd⟩
    apply Hv2 m.toLE (by unfold srvLE; exact List.mem_map_of_mem (List.mem_append_right _ hm))
    exact ⟨hd, ht⟩
  iunfold kvInv at Hkv
  icases Hkv with ⟨#Hkv, -⟩
  have HkvM := kvMainN_sub
  iinv Hkv with >Hi Hclose
  icases Hi with ⟨%L', HL', Hσ, Hh, %Hok, #Hw, HG⟩
  imod srvRLog_lb ρ.raft (⊤ \ ↑kvMainN) srvRaftN_kvMainN
    L' L $$ Hr HL' HL with ⟨HL', %Hp⟩
  ihave %HLi := srvRLogLb_idx ρ.raft L $$ HL
  imod Hclose $$ [HL' Hσ Hh HG] with -
  · inext; iexists L'; iframe HL' Hσ Hh Hw HG; ipureintro; exact Hok
  iunfold kvWork at Hw
  icases Hw with ⟨%Hsh, #Hcl, -⟩
  obtain ⟨Hsh, Hccl, Hpk, -, Hatt⟩ := Hsh
  -- (S1b) the committed log's puts are short (`clusterWorkloadOk_of`'s)
  have HpkL : logPutsOk L := srv_entry_transfer_nv _ L L' entryPutsOk
    (fun m m' he h => by
      have h1 := congrArg LogEntry.type he
      have h2 := congrArg LogEntry.data he
      simp only [EntryModel.toLE] at h1 h2
      unfold entryPutsOk at h ⊢; rw [h1, h2]; exact h)
    (fun m _ hd => fun _ hn => absurd hd hn) HLi Hp.2.2 Hpk hnv
  -- (2026-10-27) the committed log's entries are the server's log's or fillers
  have HshL : logShapeOn ρ.kv.lm L := srv_entry_transfer_nv _ L L' (entryShapeOn ρ.kv.lm)
    (fun m m' he h => by
      have h1 := congrArg LogEntry.type he
      have h2 := congrArg LogEntry.data he
      simp only [EntryModel.toLE] at h1 h2
      unfold entryShapeOn at h ⊢; rw [h1, h2]; exact h)
    (fun m ht hd => ⟨fun _ => .inl hd, fun h => absurd ht h⟩) HLi Hp.2.2 Hsh hnv
  have HcclL : ccLogOk ρ.raft.raft L := srv_entry_transfer_nv _ L L'
    (fun m => m.typ ≠ W32 0 → ccPolOk ρ.raft.raft m.data)
    (fun m m' he h => by
      have h1 := congrArg LogEntry.type he
      have h2 := congrArg LogEntry.data he
      simp only [EntryModel.toLE] at h1 h2
      rw [h1, h2]; exact h)
    (fun m ht _ h => absurd ht h) HLi Hp.2.2 Hccl hnv
  -- (2026-11-02, the cluster-rows stage) the attribute requests' members: the fillers ask nothing
  have HatL : attrLogOk ρ.raft.raft.cfg L := srv_entry_transfer_nv _ L L' (attrEntryOk ρ.raft.raft.cfg)
    (fun m m' he h => by
      have h1 := congrArg LogEntry.type he
      have h2 := congrArg LogEntry.data he
      simp only [EntryModel.toLE] at h1 h2
      unfold attrEntryOk at h ⊢; rw [h1, h2]; exact h)
    (fun m _ hd => attrEntryOk_empty _ m hd) HLi Hp.2.2 Hatt hnv
  ihave #HclL := entryClaims_transfer ρ.ids _ L L' HLi Hp.2.2 $$ Hcl
  imodintro
  isplitr
  · ipureintro; exact ⟨HshL, HpkL⟩
  iapply batchWaitOk_of_claims ρ E L (logShapeM_cc ρ.kv.lm L HshL) HcclL HatL $$ HclL HNZ HL

/-- **The workload clause in the auth mode `on`**, from the mode's KV invariant. -/
theorem clusterWorkloadOkM_of (ρ : ReqNames) (E : apply.AEnv GF) :
    kvInv (GF := GF) ρ.raft ρ.kv ∗ srvRaftLogInv ρ.raft ∗ idNoZero ρ.ids ⊢
      clusterWorkloadOkM ρ E :=
  clusterWorkloadOkOn_of ρ E

/-- **The server's raft environment meets the wrapper's discharge in the mode `on`**
(`rnEnvOk_of_cluster`'s, from `kvInv`). -/
theorem rnEnvOk_of_clusterOn (ρ : ReqNames) (E : apply.AEnv GF) (ai₀ c₀ : w64)
    (x₀ : apply.ApplyKV) (γw : RNNames GF)
    (hraft : γw.node = ρ.raft.raft) (hpre : γw.pre = ρ.raft.pre)
    (hai : uint.Z ρ.raft.ai0 = γw.pre.length) (hai0 : ρ.raft.ai0 = ai₀)
    -- (2026-10-30, the repair) the cluster at the server's rule (until then, in a dynamic
    -- cluster, its decoder; and the storage's cap)
    (hdec : γw.node.rule = srvRule ρ.rd.kv.c0 γw.node.boot)
    (id : w64) (S ST : IProp GF) (hid : γw.id = id) :
    kvInv (GF := GF) ρ.raft ρ.kv ∗ srvRaftLogInv ρ.raft ∗ clusterWorkloadOkM ρ E ⊢
      rnEnvOk (srvErM ρ E ai₀ c₀ x₀ id S ST) γw := by
  iintro ⟨#Hkv, #Hr, #Hwl⟩
  unfold rnEnvOk srvErM
  simp only
  isplitr
  · ipureintro; trivial
  isplitr
  · ipureintro; exact ⟨hraft.symm, hpre.symm, hai⟩
  isplitr
  · ipureintro; exact hdec
  isplitr
  · iexact Hr
  isplitr
  · iintro !> %m %st ⟨#Hmo, #Hrm, Hc, %Hns⟩
    -- (raft-entsize §4) the content the bundle carries, of bounded size under a data bound
    ihave %Hshm := (letI := srvStor (GF := GF) γw.node;
      sentMsg_shape (GF := GF) γw.node.cl srvClusterN γw.id st) $$ Hrm
    ihave %Hmd := srvRaftLogInv_maxData ρ.raft $$ Hr
    ihave #Hcc := (letI := srvStor (GF := GF) γw.node;
      msgOut_netContent γw.node.cl m st (2 ^ 30) (by rw [hraft]; exact Hmd) Hns
        Hshm.1.2.2.2.2.2.2.2) $$ Hmo
    -- (raft-entsize §2) today's form of the handed-out message (the bundle's)
    ihave #Hmo := (letI := srvStor (GF := GF) γw.node; msgOut_msgOwn γw.node.cl m DFrac.discard st) $$ Hmo
    rw [hraft, hid] at *
    isplitl [Hc]
    · iunfold srvMsgNet
      iexists st
      iframe Hmo Hrm Hc Hcc
    iunfold srvMsgNoSnap
    iexists st
    iframe Hmo
    ipureintro; exact Hns
  isplitr
  · iintro !> %L #HL %Hfit
    iunfold clusterWorkloadOkM at Hwl
    imod Hwl $$ HL with ⟨%Hent, #Hbw⟩
    ihave %HLi := srvRLogLb_idx ρ.raft L $$ HL
    imodintro
    imodintro
    unfold srvCM
    iframe Hbw HL
    ipureintro
    refine ⟨?_, Hent⟩
    rw [← hai0]
    exact srvIdxOk_of_W _ _ HLi Hfit
  isplitr
  · iintro !> %L #HC
    unfold srvCM
    icases HC with ⟨%Hc, -, #HL⟩
    iframe HL
    ipureintro
    rw [hai0]; exact Hc.1
  · ipureintro; trivial

/-- **The server's raft environment meets the wrapper's discharge in the auth mode `on`**. -/
theorem rnEnvOk_of_clusterM (ρ : ReqNames) (E : apply.AEnv GF) (ai₀ c₀ : w64)
    (x₀ : apply.ApplyKV) (γw : RNNames GF)
    (hraft : γw.node = ρ.raft.raft) (hpre : γw.pre = ρ.raft.pre)
    (hai : uint.Z ρ.raft.ai0 = γw.pre.length) (hai0 : ρ.raft.ai0 = ai₀)
    -- (2026-10-30, the repair) the cluster at the server's rule (until then, in a dynamic
    -- cluster, its decoder; and the storage's cap)
    (hdec : γw.node.rule = srvRule ρ.rd.kv.c0 γw.node.boot)
    (id : w64) (S ST : IProp GF) (hid : γw.id = id) :
    kvInv (GF := GF) ρ.raft ρ.kv ∗ srvRaftLogInv ρ.raft ∗
        clusterWorkloadOkM ρ E ⊢
      rnEnvOk (srvErM ρ E ai₀ c₀ x₀ id S ST) γw :=
  rnEnvOk_of_clusterOn ρ E ai₀ c₀ x₀ γw hraft hpre hai hai0 hdec id S ST hid

/-- **The certificates' invariant in the mode `on`** (`kvCertInv_alloc`'s). -/
theorem kvCertInvOn_alloc (γs : ServerRaftNames) (γk : KVNames)
    (E : CoPset) (h2 : 2 ≤ γk.log0.length) :
    ⊢ ghostMapAuth (GF := GF) γk.cok 1 (∅ : GMap w64 mvcc.Log) -∗
      ghostVar γk.hi (1 : Qp).half γk.log0.length -∗ srvRLogLb γs [] ={E}=∗
      kvCertInv γs γk := by
  iintro HC Hhi #HL
  iunfold kvCertInv
  iapply inv_alloc kvcN E
  inext
  iexists ∅, γk.log0.length, []
  iframe HC Hhi HL
  ipureintro
  refine ⟨?_, h2⟩
  intro n l hn
  simp at hn

/-- **The certificates' invariant in the auth mode `on`.** -/
theorem kvCertInvM_alloc (on : Bool) (γs : ServerRaftNames) (γk : KVNames)
    (E : CoPset) (h2 : 2 ≤ γk.log0.length) :
    ⊢ ghostMapAuth (GF := GF) γk.cok 1 (∅ : GMap w64 mvcc.Log) -∗
      ghostVar γk.hi (1 : Qp).half γk.log0.length -∗ srvRLogLb γs [] ={E}=∗
      kvCertInv γs γk := by
  cases on
  · exact kvCertInv_alloc γs γk E h2
  · exact kvCertInvOn_alloc γs γk E h2

end lemmas

section lemmasHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- A ghost variable's whole as its two halves. -/
private theorem onGhostVarHalves {A : Type} [Pos.Countable A] (γ : GName) (a : A) :
    ghostVar (GF := GF) γ 1 a ⊢ ghostVar γ (1 : Qp).half a ∗ ghostVar γ (1 : Qp).half a := by
  have h := ghostVar_split (GF := GF) γ a (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  exact wand_entails h

/-- **The mode-`on` KV invariant at the bootstrap log** (`kvInv_alloc_boot`'s: a new cluster, the
server's start log empty, its start index `0`, the consistent index `0`, the base chain with auth
on, a non-empty start log): from the client's half of raft's committed log at `bootLog` and the
KV state's variable at the bootstrap log's mode-`on` model, the invariant and the client's
`etcdKV`. The bootstrap log's entries are conf changes: of the mode-`on` log and determinate
vacuously (both ask of normal entries only). So `NewServer.specM true`'s KV invariant is
satisfiable. (2026-11-05, H-rr1) The start log and the bootstrap log at most `2 ^ 61` long (`hsm`,
as `kvInv_alloc_boot`'s). -/
theorem kvInvOn_alloc_boot (γs : ServerRaftNames) (γk : KVNames)
    (ps : List w64) (E : CoPset) {S : GMap w64 (Option GName)}
    (hpre : γs.pre = []) (hai : γs.ai0 = W64 0) (hboot : srvBootLogOk ps γs.raft.boot)
    (hcc : ∀ e ∈ γs.raft.boot, ccIdOf e.Data' = W64 0 ∧ ccBootOk γs.raft.cfg e.Data')
    (hc0 : γk.c0 = W64 0) (hch : γk.ch0 = apply.alarmChain true false false)
    (hlog : γk.log0 ≠ []) (hln : mvcc.LogNoLease γk.log0) (hlk : mvcc.LogPutsLe etcdKeyMax γk.log0)
    (hsm : γk.log0.length ≤ 2 ^ 61 ∧ γs.raft.boot.length ≤ 2 ^ 61)
    -- (auth-lease S3a) the grant prefixes' condition of the names, as `kvInv_alloc_boot`'s
    (hpo : kvPfxOk γk)
    -- (N3 3a-ii) the KV names' requested log raft's (`kvInv`'s tie, as `kvInvOff`'s)
    (hrl : γk.rlog = γs.raft.log := by first | rfl | assumption)
    -- (no-mode N3 m5a) the cluster's workload pin (FIT's, `kvInv_alloc_boot`'s), none with auth on
    (wl : Option KVWl) (hwl : ∀ w, wl = some w → mvcc.LogIn w.keys w.valMax γk.log0)
    (hwlau : γk.au = true → wl = none)
    -- (#90 pg64) the member's minimum lease TTL the cluster's (`kvInv`'s last conjunct)
    (hmt : γk.lt.mt = γs.raft.mt)
    -- (#90 pg77 (d)) the KV names' promotion extension not negative (`kvInv`'s last conjunct)
    (hD : 0 ≤ γk.lt.D)
    -- (#90 lease-timing, ledger Session 63) in a cap deployment the minimum TTL at most `MaxLeaseTTL` (`kvInv`'s
    -- last conjunct); every deployment so far has `cap = false`
    (hcapmt : γk.lt.cap = true → sint.Z γk.lt.mt ≤ 946080000 :=
      by first | (intro h; simp at h; done) | assumption)
    -- (#90 lease-timing, ttl-cap) a cap deployment has auth on (`kvInv`'s last conjunct)
    (hcapau : γk.lt.cap = true → γk.au = true :=
      by first | (intro h; simp at h; done) | assumption) :
    ⊢ srvRLog (GF := GF) γs (bootEntries γs.raft.boot) -∗
      ghostVar γk.st 1 (kvStateOf (kvModel γk (bootEntries γs.raft.boot))) -∗
      monoListAuthOwn γk.hist 1 [srvAuthSt0] -∗ kvWlIs γk wl -∗
      ghostVar γk.dep 1 ([] : List w64) -∗
      -- (#90, the promise ghost's S4) the lease timing's invariants, allocated by the caller (`leaseTimeInvK_alloc`)
      leaseTimeInvK γk γs -∗
      -- (#90, the promise ghost's S6) the epoch owners' authority (empty) and the spenders' (`S`)
      ghostMapAuth γk.lt.eo 1 (∅ : GMap Nat (Option GName)) -∗ ghostMapAuth γk.lt.sp 1 S -∗
      -- (#90 pg55, S8c) the grant stamps' authority and the grant-once tokens' names' (both empty, `gsInvK_init`)
      ghostMapAuth γk.lt.gs 1 (∅ : GMap w64 Rat) -∗ ghostMapAuth γk.lt.go 1 (∅ : GMap w64 GName) -∗
      -- (#90 D3) the revoke rights' authority (empty, `gsInvK_init`)
      ghostMapAuth γk.rt 1 (∅ : GMap w64 Unit) ={E}=∗
      kvInv γs γk ∗ etcdKV γk (kvStateOf (kvModel γk (bootEntries γs.raft.boot))) ∗
        authHistView γk [srvAuthSt0] := by
  generalize hbl : γs.raft.boot = bootLog at hboot hcc hsm ⊢
  iintro HL Hv Hh #Hpin Hdep #Hlti Heo Hsp Hgs Hgo Hrt
  icases onGhostVarHalves γk.st _ $$ Hv with ⟨Hv1, Hv2⟩
  -- the other half: the clients' (#90, ported from `lease-kvswitch`: in every lease mode and auth setting;
  -- until then the share invariant's in a granting cluster with auth off)
  ihave Hv2 : etcdKV γk (kvStateOf (kvModel γk (bootEntries bootLog))) $$ [Hv2]
  · iunfold etcdKV; iexact Hv2
  -- (#90) the deposits' invariant, with no deposit
  icases onGhostVarHalves γk.dep _ $$ Hdep with ⟨Hd1, Hd2⟩
  imod inv_alloc kvDepN E (iprop(∃ D : List w64, ghostVar γk.dep (1 : Qp).half D ∗
      [∗list] i ∈ D, depositAU γk i)) $$ [Hd2] with #Hsh
  · inext
    iexists []
    iframe Hd2
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2
    itrivial
  ihave #Hsh : kvDepInv γk $$ []
  · iunfold kvDepInv; iexact Hsh
  icases authHist_split γk [srvAuthSt0] $$ Hh with ⟨Hhv, Hh⟩
  have hent : ∀ (n : Nat) (m : EntryModel), (bootEntries bootLog)[n]? = some m →
      uint.Z m.index = (n : Int) + 1 ∧ m.typ = W32 1 ∧ isConfChangeEncoding m.data ∧
        ccIdOf m.data = W64 0 := by
    obtain ⟨-, -, hk⟩ := hboot
    intro n m hm
    unfold bootEntries at hm
    rw [List.getElem?_map] at hm
    cases he : bootLog[n]? with
    | none => rw [he] at hm; simp at hm
    | some e =>
      rw [he] at hm
      simp only [Option.map_some, Option.some.injEq] at hm
      subst hm
      obtain ⟨-, hi, ht, ⟨cm, hd, -⟩⟩ := hk n e he
      refine ⟨hi, ht, ?_, (hcc e (List.mem_of_getElem? he)).1⟩
      unfold isConfChangeEncoding
      show (ccDecodeV1 e.Data').isSome = true
      rw [hd]; rfl
  have hty : ∀ m ∈ bootEntries bootLog, m.typ = W32 1 := by
    intro m hm
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hm
    exact (hent n m hn).2.1
  have hconf : ∀ m ∈ bootEntries bootLog, m.typ ≠ W32 0 := fun m hm h0 => by
    rw [hty m hm] at h0; exact absurd h0 (by decide)
  have hok : plainLogOn γk.lm (bootEntries bootLog) ∧
      detLogOn γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) (bootEntries bootLog) ∧
      srvIdxOkW γs.ai0 (bootEntries bootLog) ∧
      uint.Z γk.c0 ≤ uint.Z γs.ai0 ∧ γk.ch0 = apply.alarmChain true false false ∧
      (γk.log0 ≠ [] ∧ mvcc.LogNoLease γk.log0) ∧ γk.rlog = γs.raft.log ∧
      kvLogSmall γk (bootEntries bootLog) ∧ cmpLogOk γk (bootEntries bootLog) ∧
      (γk.au = false → noAdminAbove γk.c0 (bootEntries bootLog)) ∧
      ttlNxLog γk.lt.cap (bootEntries bootLog) := by
    refine ⟨?_, ?_, ?_, ?_, hch, ⟨hlog, hln⟩, hrl, ⟨hsm.1, by unfold bootEntries; simpa using hsm.2⟩,
      fun i m hm h0 => absurd h0 (by rw [hty m (List.mem_of_getElem? hm)]; decide),
      fun _ m hm _ h0 => absurd h0 (by rw [hty m hm]; decide),
      fun m hm _ h0 => absurd h0 (by rw [hty m hm]; decide)⟩
    · intro m hm h0
      rw [hty m hm] at h0
      exact absurd h0 (by decide)
    · intro i m hm h0
      rw [hty m (List.mem_of_getElem? hm)] at h0
      exact absurd h0 (by decide)
    · intro n m hm
      obtain ⟨hi, ht, hc, -⟩ := hent n m hm
      refine ⟨?_, Or.inr ⟨ht, hc⟩⟩
      rw [hai, hi]; word
    · rw [hc0, hai]; word
  have hshape : logShapeOn γk.lm (bootEntries bootLog) := by
    intro m hm
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hm
    obtain ⟨-, ht, -, hid⟩ := hent n m hn
    refine ⟨fun h0 => ?_, fun _ => hid⟩
    rw [ht] at h0; exact absurd h0 (by decide)
  have hccl : ccLogOk γs.raft (bootEntries bootLog) := by
    intro m hm _
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hm
    obtain ⟨-, -, hk⟩ := hboot
    unfold bootEntries at hn
    rw [List.getElem?_map] at hn
    cases he : bootLog[n]? with
    | none => rw [he] at hn; simp at hn
    | some e =>
      rw [he] at hn
      simp only [Option.map_some, Option.some.injEq] at hn
      subst hn
      exact ccPolOk_of_boot _ _ (hcc e (List.mem_of_getElem? he)).2
  ihave #Hcl := entryClaims_conf (GF := GF) γk.ids (bootEntries bootLog) (fun m hm => by
    rw [hty m hm]; decide)
  iunfold kvInv
  imod inv_alloc kvMainN E (iprop(∃ L : List EntryModel,
      srvRLog γs L ∗
      ghostVar γk.st (1 : Qp).half (kvStateOf (kvModel γk L) (kvLeases γk L)) ∗
      monoListAuthOwn γk.hist (1 : Qp).half (admStates γk L) ∗
      ⌜plainLogOn γk.lm L ∧ detLogOn γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) L ∧ srvIdxOkW γs.ai0 L ∧
        uint.Z γk.c0 ≤ uint.Z γs.ai0 ∧ γk.ch0 = apply.alarmChain true false false ∧
        (γk.log0 ≠ [] ∧ mvcc.LogNoLease γk.log0) ∧ γk.rlog = γs.raft.log ∧ kvLogSmall γk L ∧
        cmpLogOk γk L ∧ (γk.au = false → noAdminAbove γk.c0 L) ∧ ttlNxLog γk.lt.cap L⌝ ∗
      kvWork γs.raft γk L ∗ kvGrantDepM γk L ∗ eoInvK γk L ∗ gsInvK γk L))
    $$ [HL Hv1 Hh Hd1 Heo Hsp Hgs Hgo Hrt] with #Hinv
  · inext
    iexists bootEntries bootLog
    rw [kvLeasesOn_conf γk _ hconf]
    iframe Hv1
    rw [admStates_conf γk _ (fun m hm h0 => by rw [hty m hm] at h0; exact absurd h0 (by decide))]
    iframe Hh
    isplitl [HL]
    · iexact HL
    isplitr
    · ipureintro; exact hok
    isplitr
    · iunfold kvWork
      iframe Hcl
      isplitr
      · ipureintro
        exact ⟨hshape, hccl, fun m hm => entryPutsOk_conf m (by rw [hty m hm]; decide), hlk,
          fun m hm => attrEntryOk_conf _ m (by rw [hty m hm]; decide)⟩
      · iexists wl; iframe Hpin; ipureintro
        exact ⟨fun w hw => ⟨hwl w hw, fun m hm => entryInW_conf w m (hconf m hm)⟩, hwlau⟩
    isplitl [Hd1]
    rotate_left
    · isplitl [Heo Hsp]
      · iapply (eoInvK_init (GF := GF) γk _ S (claimsOf_noNormal γk _ hconf)) $$ Heo Hsp
      · iapply (gsInvK_init (GF := GF) γk _ (logRevGrantIds_none _ _ hconf)) $$ Hgs Hgo Hrt
    · iunfold kvGrantDepM
      isplitr
      · iapply kvGrantIds_nil γk _ (logRevGrantIds_none _ _ hconf) hpo
      iunfold kvDepHalfM
      split
      · itrivial
      iunfold kvDepHalf
      have hd0 : depIds γk (kvModelSt γk (bootEntries bootLog)) = [] := by
        unfold depIds kvModelSt; rw [kvLeasesOn_conf γk _ hconf]; split <;> rfl
      rw [hd0]; iexact Hd1
  imodintro
  iframe Hinv Hsh Hlti Hhv Hv2
  ipureintro; exact ⟨hmt, hD, hcapmt, hcapau⟩

end lemmasHF

end EtcdGrove
end Perennial
