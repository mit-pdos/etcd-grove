/- Lean-first (no Rocq counterpart).

**DRAFT (etcd_safe D3 restart line, D3-2; `notes/etcd-restart-axioms-packet.md` §1.5): the keep-mode built part**
that `NewServer.specG_distK`'s success arm states (AR-1's fix (A), `/shared/tmp/ar1/verdict.md` §2; P5s's G2,
`notes/etcd-dist-p5s.md` §4). In keep mode the member's generation keeps the graceful stop's token `token γ.wal.stop`
in its crash slot (`srvDurKeep`), so the raft loop does not hold it: `rnWalTokLK` is `rnWalTokL` without it, and
`srvBuiltGK` is `srvBuiltG` (`ServerOn.lean`) with `rnWalTokLK` in place of `rnWalTokL` and nothing else. Both are
weakenings of today's (`srvBuiltG_keep`): the in-process construction gives them, the stop's token set aside.

What is left to G2's keep-mode work, not here: the loop's escrow `rnDoneEsc` (inside `isRaftNode`) becomes the
keep mode's `rnDoneEscK`, and `newRaftNode`'s, `raftNode.start`'s, `run`'s and `Start`'s specs get their keep-mode
forms over `srvBuiltGK` (`onStop` leaving the records inside `rnDurInvK`, P5's `memberStop.law`). Once
`srvBuiltG` is mode-parametric there, this module goes. A definition only: no axiom, no proof of a spec.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ServerOn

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

/-- **The loop's share of the WAL in keep mode**: `rnWalTokL` without the stop's claim `token γ.wal.stop`, which
the member's crash slot keeps (`srvDurKeep`). -/
def rnWalTokLK (γ : RNNames GF) (r : Loc) : IProp GF :=
  iprop(rnWalTok γ r (1 : Qp).half ∗
    ∃ (st : GoInterface) (cid : w64), rnStorageAddr r ↦□ st ∗
      walMetaIs γ.wal.h γ.id cid ∗ walPurgeRight γ.wal.h ∗ walStorRd st γ.wal.h)

theorem rnWalTokL_keep (γ : RNNames GF) (r : Loc) :
    rnWalTokL γ r ⊢ token γ.wal.stop ∗ rnWalTokLK γ r := by
  unfold rnWalTokL rnWalTokLK
  iintro ⟨H1, Hs, H2⟩
  iframe Hs H1 H2

/-- **The built part in keep mode** (see the file header): `srvBuiltG`'s rows, the loop's WAL share `rnWalTokLK`. -/
def srvBuiltGK (on : Bool) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat) : IProp GF :=
  iprop("#Hci" ∷ isServerCI s γ ci γr.raft.raft.cl ∗
    "#Hfb" ∷ (∃ v : SrvFields, srvFieldsBuiltNA s γ ci γr.raft.raft.cl TM E v) ∗
    "#Hreqb" ∷ (∃ v : ReqFields, srvReqBuiltM on s E ρ v) ∗
    "#Hrdb" ∷ (∃ v : ReadFields, srvReadBuiltNK s E v) ∗
    "#Hrunb" ∷ (∃ v : RunFields, srvRunBuilt s v) ∗
    -- (M2, S4) the compactor's run, once (`start` spends it)
    "Hcrun" ∷ (∃ c : GoInterface, srvCompactorAddr s ↦□ c ∗ compactorRun s E c) ∗
    "#Hsab" ∷ srvApplyAllBuilt s γr ∗
    "#Hai" ∷ srvAppliedInvM on s E γr ∗
    "#Hkvi" ∷ srvKVInvsM on s E γr ∗
    "#Hti" ∷ inv srvN (∃ t : w64, sync.atomic.ownUint64 (srvTermAddr s) (DFrac.own 1) t) ∗
    "#Hci'" ∷ srvCommittedInv s γr ∗
    "#Hrn" ∷ isRaftNode Er γn (srvRAddr s) ∗
    "%HEr" ∷ ⌜Er.C = srvCM on ρ E ai₀ c₀ x₀ ∧ Er.γr = γr ∧
      (uint.Z c₀ ≤ uint.Z ai₀ ∧ γn.pre = [] ∧ ai₀ = W64 0) ∧
      -- (R2d'a A6, DRAFT) a first start: the restart point's backend log `γn.a0` empty; (keepfix (c)
      -- step 1, T2, 2026-11-28) and its start term `0` (`StartNode`'s)
      γn.a0 = [] ∧ γn.t0 = W64 0⌝ ∗
    -- (2026-10-30, the repair) the apply side's half of the node's running token
    "Hrunh" ∷ (letI := srvStor (GF := GF) γn.node; nodeRunning γn.nl γn.node.cl srvClusterN (1 : Qp).half) ∗
    -- (2026-10-31) the WAL's open token: the apply side's half (its disk snapshot's `SaveSnap`, which
    -- `run` gives the raft loop with `raftNode.stop`) and the loop's (`raftNode.start`'s); the disk
    -- cooperating (`storage.diskOk`, `NewServer`'s premise)
    "Hwth" ∷ rnWalTokA γn (srvRAddr s) (1 : Qp).half ∗ "Hwtl" ∷ rnWalTokLK γn (srvRAddr s) ∗
    "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
    -- (2026-11-02, the lease-grant plan's D2) in a cluster that grants leases, the open
    -- cases (`srvGrantOpen`, `NewServer`'s precondition); (2026-11-04, the lease-expiry plan's
    -- Part C) as the lease subsystem's sealed premise at some mode (`lease.runCfg`)
    "%Hslg" ∷ ⌜∃ m : lease.Mode, lease.runCfg (GF := GF) γr.kv.lm m⌝ ∗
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
    "Hlc" ∷ (∃ n : Loc, srvLeaderChangedAddr s ↦ n) ∗
    "Hsc" ∷ (∃ n : w64, srvSnapCountAddr s ↦ n) ∗
    -- (auth-lease S4, 2026-11-16, L1 option 1) in the cluster's no-snapshot mode at least the
    -- receipts' bound (`isServerApplyAll`'s, `compactRaftLog` at index `1`)
    "Hscu" ∷ (∃ n : w64, srvSnapCatchUpAddr s ↦ n ∗
      ⌜clusterNoSnap γr.raft.raft.cl → receiptBound GF ≤ uint.Z n⌝) ∗
    "Hwg" ∷ srvWgAddr s ↦ (zero_val sync.WaitGroup) ∗
    "HwgMu" ∷ srvWgMuAddr s ↦ (zero_val sync.RWMutex) ∗
    "Hcomm" ∷ (∃ c : w64, srvCommittedOwn γr c) ∗
    "Hnot" ∷ (∃ x : Loc × NeedNames, ghostVar γr.notifier 1 x) ∗
    "Happ" ∷ applyBuiltNAM on s γ ci b E γr ai₀ c₀ x₀ ∗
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
    "Hua" ∷ srvUberRowM on s E x₀ ∗
    "Hwtok" ∷ idWaitTok ρ.ids ∗
    -- (2026-10-26, D22 J1a) what the snapshot path takes of the construction (`SnapRO.lean`)
    "Hsnapb" ∷ srvSnapBoot s ci E γr γ)

/-- `srvBuiltGK` is a weakening of `srvBuiltG`: the stop's token set aside. -/
theorem srvBuiltG_keep (on : Bool) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat) :
    srvBuiltG on s γ ci TM E ρ γr Er γn b ai₀ c₀ x₀ N ⊢
      token γn.wal.stop ∗ srvBuiltGK on s γ ci TM E ρ γr Er γn b ai₀ c₀ x₀ N := by
  unfold srvBuiltG srvBuiltGK
  iintro ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, Hwtl, Hrest⟩
  icases rnWalTokL_keep (GF := GF) γn (srvRAddr s) $$ Hwtl with ⟨Hs, Hwtl⟩
  iframe Hs H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 Hwtl Hrest

end defs

end EtcdGrove
end Perennial

end
