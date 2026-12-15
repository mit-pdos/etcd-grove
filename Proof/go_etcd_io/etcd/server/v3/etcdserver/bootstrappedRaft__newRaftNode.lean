/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrappedRaft__newRaftNode.lean`.
Lean-first (no Rocq counterpart). Its callees with specs: raft's node API's `StartNode`
(`StartNode.spec`, at the cluster's storage model, `srvStor`) and `newRaftNode`; Perennial's `sync.Mutex.Lock`/`Unlock` are
its linked results, used directly; `NewStorage`'s contract is a law (`rnNewStorageOk.law`, wal-nostorageok,
2026-11-21); the rest are the contracts the spec takes (`InvNodeStart.lean`). (2026-10-27: over the node API; until then raft's `StartNode.spec`.)
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedRaft__newRaftNode
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.newRaftNode
public import Perennial.Proof.sync
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashFresh
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.DurOwnR

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

set_option maxHeartbeats 0 in
theorem bootstrappedRaft.newRaftNode.wp_proof
    (wp_StartNode : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      StartNode.spec (GF := GF) (hG := hG))
    (wp_RestartNode : ∀ γr : SrvRaft, letI := srvStor (GF := GF) γr;
      RestartNode.spec (GF := GF) (hG := hG))
    (wp_newRaftNode : _root_.Perennial.EtcdGrove.newRaftNode.spec (GF := GF) (hG := hG))
    -- (wal-nostorageok, 2026-11-21: until then the spec's premise `rnNewStorageOk`) `NewStorage`'s contract,
    -- proved over the real WAL (`rnNewStorageOk_law_holds`)
    (hNewStorage : rnNewStorageOk.law (GF := GF) (hG := hG))
    -- (P5, 2026-11-25) the crash-aware durability's allocation at a restart (isolated: the restart slot's
    -- restatement is pending, #50)
    (hRestartAlloc : rnRestartAllocK.law (GF := GF)) :
    bootstrappedRaft.newRaftNode.spec (GF := GF) (hG := hG) := by
  intro E γr b ss wal cl sd dq bv cv lok γs pre hw pv ps ctxs Q bt k0 sdK sdO ln
  letI := srvStor (GF := GF) γr
  intro SV hPers hValid
  wp_start as Hpre
  iNamed Hpre
  obtain ⟨Hhb, HwalW, HtrC⟩ := Hraft
  icases typedPointsto_not_null_dup _ _ _ $$ Hb with ⟨Hb, %Hbnn⟩
  iStructNamedSuffix Hb "B"
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hraft : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
  · iPkgInit
  ihave #Hpkgs : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
  · iPkgInit
  ihave #Hpkgm : isPkgInit (PROP := IProp GF)
    pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  (try wp_auto)
  ihave %Hlen := ownSlice_len _ _ _ $$ Hpeers
  -- (restart S3 item 5) `len(b.peers) == 0`: `RestartNode` at a restart, `StartNode` fresh; joined
  -- at the node `nn`, its key `K` and what the start gives of the boot
  wp_join iprop(∃ (nn : NodeH) (K : GName) (view : GoSlice),
      terms_ptr ↦ view ∗ view ↦*□ bt.seedRuns ∗
      n_ptr ↦ interface.mkOk (go.GoType.PointerType node.ty) #nn.loc ∗ b_ptr ↦ b ∗
      b.[bootstrappedRaft, go!"config"] ↦{dq} bv.config' ∗ b.[bootstrappedRaft, go!"storage"] ↦{dq} bv.storage' ∗
      b.[bootstrappedRaft, go!"peers"] ↦{dq} bv.peers' ∗ bv.peers' ↦*{dq} pv ∗
      isNode nn γr.cl srvClusterN cv.ID' ∗ nodeRunning nn γr.cl srvClusterN 1 ∗ nodeTagPin γr.cl nn SV ∗
      rnBootPost γr nn K bv cv ps ctxs bt ∗ Q K ∗
      -- (P5) the crash-aware durability, allocated once the node is started
      ∃ νk : WalNamesK GF, ⌜νk.ν.h = hw ∧ νk.sd = sdK⌝ ∗
        rnDurInvK γr cv.ID' νk hw ∗ □ νk.bc ∗ nodeArm nn γr.cl νk.x ∗ token νk.ν.app ∗ walCommitLb νk.ν (bt.view γr).l ∗
        -- (hNS H4) the view's half, the stop's token and (CS-5) at a first start the crash tokens, or the lend's
        -- closings
        rnBootOwn γr cv.ID' νk bt ln)
    at next with [n terms b configB peersB storageB Hc Hpeers Hboot Hwal] as ⟨%nn, %K, %view, terms, #Hseed, n, b, configB, storageB, peersB, Hpeers,
      #Hnode, Hrun, #Hpin, Hbpost, HQ, %νk, %Hνk, #Hdur, #Hbcν, #Harm, Hwap, #Hwlb, Hown⟩
  · cases bt with
    | fresh =>
      cases ln with
      | some l =>
        -- (hNS H4) a lent first start: the vacancy armed at `l.x` by the caller; raft's durable state read by
        -- `StartNode` through the lend's update, the durability allocated after it under the lend's second part
        iunfold rnBootPre at Hboot
        icases Hboot with ⟨%Hcfg, Hbs, Hboot, Hvac⟩
        iunfold rnBootWal at Hwal
        iunfold rnFreshLendK at Hwal
        icases Hwal with ⟨Hau, Hlend⟩
        have Hpvne : pv ≠ [] := by
          intro h; have := Hcfg.peers; subst h; simp at this; exact Hcfg.peersNe this
        have Hlen0 : decide (bv.peers'.len = W64 0) = false := by
          apply decide_eq_false
          intro h
          apply Hpvne
          apply List.eq_nil_of_length_eq_zero
          rw [Hlen.1, h]
          rfl
        rw [Hlen0]
        (try wp_auto)
        iapply wp_ncfupd_post _ _ rfl
        wp_apply (wp_StartNode γr γr.cl srvClusterN ps ctxs bv.config' cv lok
            ⟨go.GoType.PointerType MemoryStorage.ty, #bv.storage'⟩
            memSnapEmpty.Metadata'.ConfState' l.Qr Q
            bv.peers' dq pv SV hValid Hcfg.valid Hcfg.logger Hcfg.storage Hcfg.inflight Hcfg.noForwarding
            Hcfg.readOnly Hcfg.ccValidation Hcfg.sizes Hcfg.noAsync (fun _ => Hcfg.maxMsg) Hcfg.applied
            rfl rfl rfl rfl rfl Hcfg.peers Hcfg.traceLogger HtrC l.x) $$ [Hc Hbs Hboot Hvac Hau Hpeers]
          as %nd ⟨%n', %K, %Hnd, #Hfresh, #Hnode, Hdrv, Hncfg, Hrun, #Hpin, #Harm, Hqr, HQ, Hpeers⟩
        · iframe #; iframe Hc Hpeers Hboot Hvac Hau
          iExactEq Hbs; rfl
        subst Hnd
        (try wp_auto)
        -- the allocation, at the step's crash token: the lend's second part
        iintro Hnc
        -- (ruling (C), WAL lead 6) the allocation handed, at the lend's two halves of the WAL's abstract state
        imod Hlend $$ Hqr Hnc with ⟨Hnc, HrS, Hwh, %γwa, %mda, Hg1, Hg2, Hclose⟩
        imod rnFreshAllocK_holds ∅ γr cv.ID' l.x sdK hw iprop(True) γwa mda $$ Hwh HrS Hg1 Hg2
          with ⟨%νk, %Hνk, #Hdur, Hwv, Hwst, Hwap, #Hwlb, Htk, #Hhd, -⟩
        have Hνk3 : νk.x = l.x ∧ νk.sd = sdK ∧ νk.ν.h = hw := ⟨Hνk.1, Hνk.2.1, Hνk.2.2.1⟩
        have Hνk2 : νk.ab = walAbsPartK γwa mda ∧ νk.rk = 0 := ⟨Hνk.2.2.2.2.1, Hνk.2.2.2.2.2⟩
        imod Hclose $$ %νk %Hνk3 %Hνk2 Hhd Hdur Hwv Htk Hwst with Hqa
        -- (I-W; v6 §2.2 step 2 phase 2) the boot-bit guard, `True` here
        ihave #Hbcν : □ νk.bc $$ []
        · rw [Hνk.2.2.2.1]; imodintro; itrivial
        imodintro
        iframe Hnc
        isplitr
        · itrivial
        iexists n', K, slice.nil
        ihave #Hseed := ownSlice_nil (GF := GF) (V := replayTermRun) DFrac.discard
        simp only [RNBoot.seedRuns]
        iframe terms Hseed n b configB storageB peersB Hpeers Hnode Hrun Hpin HQ
        isplitl [Hdrv Hncfg]
        · simp only [rnBootPost]
          iframe Hfresh Hncfg
          iExactEq Hdrv; rfl
        iexists νk
        simp only [RNBoot.view, rnBootOwn]
        iframe Hdur Hbcν Hwap Hwlb Hqa
        isplitr
        · ipureintro; exact ⟨Hνk.2.2.1, Hνk.2.1⟩
        isplitr
        · rw [Hνk.1]; iexact Harm
        ipureintro; exact Hνk.1
      | none =>
        iunfold rnBootPre at Hboot
        icases Hboot with ⟨%Hcfg, Hbs, Hboot, Hvac, Hrst⟩
        -- (2026-11-21, the crash invariant) the vacancy armed; (CS-5, 2026-12-02) its crash token kept for
        -- the generation's crash (`rnBootKeep`)
        imod nodeVacant_arm γr.cl cv.ID' ⊤ $$ Hvac with ⟨%x, Hvac, Hct⟩
        have Hpvne : pv ≠ [] := by
          intro h; have := Hcfg.peers; subst h; simp at this; exact Hcfg.peersNe this
        have Hlen0 : decide (bv.peers'.len = W64 0) = false := by
          apply decide_eq_false
          intro h
          apply Hpvne
          apply List.eq_nil_of_length_eq_zero
          rw [Hlen.1, h]
          rfl
        rw [Hlen0]
        (try wp_auto)
        -- `raft.StartNode(b.config, b.peers)`: the node API's unified `StartNode` (its update over
        -- `▷ raftState`, with the crash token: `StartNode.au_nc`)
        ihave Hrst : ▷ raftState γr.cl cv.ID' RaftState.init $$ [Hrst]
        · imodintro; iexact Hrst
        ihave Hau : AU <{ ∃∃ (S : RaftState), ▷ raftState γr.cl cv.ID' S ∗ ⌜S = RaftState.init⌝ }>
            @ ⊤ \ ↑srvClusterN, ∅
            <{ raftState γr.cl cv.ID' S, COMM raftState γr.cl cv.ID' RaftState.init }> $$ [Hrst]
        · iauintro
          unfold atomic_acc
          iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑srvClusterN from
            Std.LawfulSet.empty_subset)
          iintro Hclose
          isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
          iexists RaftState.init
          iframe Hrst
          isplitr
          · ipureintro; rfl
          isplit
          · iintro ⟨H, -⟩
            imod Hclose with -
            imodintro
            iexact H
          · iintro H
            imod Hclose with -
            imodintro
            iexact H
        ihave Hau := StartNode.au_nc _ _ _ _ $$ Hau
        iapply wp_fupd
        wp_apply (wp_StartNode γr γr.cl srvClusterN ps ctxs bv.config' cv lok
            ⟨go.GoType.PointerType MemoryStorage.ty, #bv.storage'⟩
            memSnapEmpty.Metadata'.ConfState' (raftState γr.cl cv.ID' RaftState.init) Q
            bv.peers' dq pv SV hValid Hcfg.valid Hcfg.logger Hcfg.storage Hcfg.inflight Hcfg.noForwarding
            Hcfg.readOnly Hcfg.ccValidation Hcfg.sizes Hcfg.noAsync (fun _ => Hcfg.maxMsg) Hcfg.applied
            rfl rfl rfl rfl rfl Hcfg.peers Hcfg.traceLogger HtrC x) $$ [Hc Hbs Hboot Hvac Hau Hpeers]
          as %nd ⟨%n', %K, %Hnd, #Hfresh, #Hnode, Hdrv, Hncfg, Hrun, #Hpin, #Harm, Hrst, HQ, Hpeers⟩
        · iframe #; iframe Hc Hpeers Hboot Hvac Hau
          iExactEq Hbs; rfl
        subst Hnd
        -- (P5) the crash-aware durability over the fresh records, at raft's initial state
        iunfold rnBootWal at Hwal
        imod rnDurK_alloc_fresh γr cv.ID' x sdK hw iprop(True) $$ Hwal Hrst
          with ⟨%νk, %Hνk, #Hdur, Hwv, Hwst, Hwap, #Hwlb, Htk⟩
        -- (I-W; v6 §2.2 step 2 phase 2) the boot-bit guard, `True` here
        ihave #Hbcν : □ νk.bc $$ []
        · rw [Hνk.2.2.2.1]; imodintro; itrivial
        imodintro
        (try wp_auto)
        isplitr
        · itrivial
        iexists n', K, slice.nil
        ihave #Hseed := ownSlice_nil (GF := GF) (V := replayTermRun) DFrac.discard
        simp only [RNBoot.seedRuns]
        iframe terms Hseed n b configB storageB peersB Hpeers Hnode Hrun Hpin HQ
        isplitl [Hdrv Hncfg]
        · simp only [rnBootPost]
          iframe Hfresh Hncfg
          iExactEq Hdrv; rfl
        iexists νk
        simp only [RNBoot.view, RNBoot.isFresh, rnBootOwn]
        iframe Hdur Hbcν Hwv Hwst Hwap Hwlb
        isplitr
        · ipureintro; exact ⟨Hνk.2.2.1, Hνk.2.1⟩
        simp only [rnBootKeep]
        rw [Hνk.1]
        iframe Harm Htk Hct
    | restart σ cs S a m A₀ =>
      cases ln with
      | some l =>
        -- (member-start lead 20, ledger 2026-12-13) an owner-held restart: the durability allocated before the call
        -- (raft's durable state in its body), `RestartNode`'s read served by it (`durOwn_restartAU`)
        iunfold rnBootPre at Hboot
        icases Hboot with ⟨%Hpure, Hbs, #Hclu, #Hfits, Hvac, #Hconf⟩
        obtain ⟨Hcfg, Hba, Hac, Hboot, Hcs, Hhold, Hnsm⟩ := Hpure
        iunfold rnBootWal at Hwal
        icases Hwal with ⟨%νk, %Hνk, #Hdur, #Hbcν, Hwv, Hwap, #Hwlb, Hqa⟩
        have Hlen0 : decide (bv.peers'.len = W64 0) = true := by
          apply decide_eq_true
          have h1 := Hlen.1
          rw [Hcfg.peersNil] at h1
          simp at h1
          word
        rw [Hlen0]
        (try wp_auto)
        wp_bind (App (Val (@! replayTermsFromStorage)) (Val #bv.storage'))
        iapply Hbs
        inext
        iintro %out ⟨#Hseed, Hbs⟩
        (try wp_auto)
        -- `raft.RestartNode(b.config)`: its update over the durability's body
        ihave Hau : iprop(notCrashed -∗
            AU <{ ∃∃ (S' : RaftState), ▷ raftState γr.cl cv.ID' S' ∗ ⌜StorageHolds S' σ⌝ }> @ ⊤ \ ↑srvClusterN, ∅
              <{ raftState γr.cl cv.ID' S', COMM notCrashed ∗
                (rnWalViewKF νk ((⟨S, σ.hs, none, srvLE ⟨γr, [], W64 0⟩ (A₀.take σ.b)⟩ : WalView), none) false ∗
                  ⌜S' = durOf ((⟨S, σ.hs, none, srvLE ⟨γr, [], W64 0⟩ (A₀.take σ.b)⟩ : WalView), none)⌝) }>) $$ [Hwv]
        · iintro Hnc
          iapply (durOwn_restartAU γr cv.ID' νk hw
            ((⟨S, σ.hs, none, srvLE ⟨γr, [], W64 0⟩ (A₀.take σ.b)⟩ : WalView), none) false σ
            (by simp only [durOf]; exact Hhold.holds)) $$ Hdur Hwv Hnc
        iapply wp_fupd
        wp_apply (wp_RestartNode γr γr.cl srvClusterN bv.config' cv lok
            ⟨go.GoType.PointerType MemoryStorage.ty, #bv.storage'⟩ σ cs a m
            (fun S'' => iprop(rnWalViewKF νk ((⟨S, σ.hs, none, srvLE ⟨γr, [], W64 0⟩ (A₀.take σ.b)⟩ : WalView), none) false ∗
                  ⌜S'' = durOf ((⟨S, σ.hs, none, srvLE ⟨γr, [], W64 0⟩ (A₀.take σ.b)⟩ : WalView), none)⌝)) Q
            SV hValid Hcfg.valid Hcfg.logger Hcfg.storage Hcfg.inflight Hcfg.noForwarding
            Hcfg.readOnly Hcfg.ccValidation Hcfg.sizes Hcfg.noAsync (fun _ => Hcfg.maxMsg)
            (Or.inl (by rw [Hcfg.applied]; rfl)) (by rw [Hcfg.applied]; simpa using Hba) (Nat.le_trans Hac σ.commit_le_rcommit)
            (Nat.le_trans Hboot σ.commit_le_rcommit) Hcs Hnsm
            Hcfg.traceLogger HtrC l.x)
          $$ [Hc Hbs Hvac Hau]
          as %nd ⟨%n', %S', %l', %K, %Hnd, #Hnode, #Hl, %Hll, %-, Hdrv, Hncfg, Hrun, #Hpin, #Harm, #Hst0, Hrst, HQ⟩
        · iframe #; iframe Hc Hvac Hau
          rw [Hcfg.applied]
          iExactEq Hbs; rfl
        subst Hnd
        icases Hrst with ⟨Hwv, %HSS⟩
        simp only [durOf] at HSS
        subst HSS
        imodintro
        (try wp_auto)
        isplitr
        · itrivial
        iexists n', K, out
        simp only [RNBoot.seedRuns]
        iframe terms Hseed n b configB storageB peersB Hpeers Hnode Hrun Hpin HQ
        isplitl [Hdrv Hncfg]
        · simp only [rnBootPost]
          iexists l'
          iframe Hl Hncfg Hst0
          isplitr
          · ipureintro; rw [Hll, Hcfg.applied]; simp
          iExactEq Hdrv
          rw [StorContents.rhsAt_of_tv Hhold.2.2.2.1 Hhold.2.2.2.2.1, StorContents.rhs_of_le σ Hhold.2.2.2.2.2.1]
          rfl
        iexists νk
        simp only [RNBoot.view]
        iframe Hdur Hbcν Hwap Hwlb
        isplitr
        · ipureintro; exact ⟨Hνk.2.2, Hνk.2.1⟩
        rw [Hνk.1]
        iframe Harm
        simp only [RNBoot.view, rnBootOwn]
        iframe Hwv Hqa
        ipureintro; exact Hνk.1
      | none =>
        iunfold rnBootPre at Hboot
        icases Hboot with ⟨%Hpure, Hbs, #Hclu, #Hfits, ⟨%x, Hvac⟩, Hrst, #Hconf⟩
        obtain ⟨Hcfg, Hba, Hac, Hboot, Hcs, Hhold, Hnsm⟩ := Hpure
        have Hlen0 : decide (bv.peers'.len = W64 0) = true := by
          apply decide_eq_true
          have h1 := Hlen.1
          rw [Hcfg.peersNil] at h1
          simp at h1
          word
        rw [Hlen0]
        (try wp_auto)
        wp_bind (App (Val (@! replayTermsFromStorage)) (Val #bv.storage'))
        iapply Hbs
        inext
        iintro %out ⟨#Hseed, Hbs⟩
        (try wp_auto)
        -- `raft.RestartNode(b.config)`: the update checks that the storage holds `S` (under a later:
        -- `raftState` is not timeless)
        ihave Hrst : ▷ raftState γr.cl cv.ID' S $$ [Hrst]
        · imodintro; iexact Hrst
        ihave Hau : AU <{ ∃∃ (S' : RaftState), ▷ raftState γr.cl cv.ID' S' ∗ ⌜StorageHolds S' σ⌝ }>
            @ ⊤ \ ↑srvClusterN, ∅
            <{ raftState γr.cl cv.ID' S',
              COMM (fun S'' => iprop(raftState γr.cl cv.ID' S'' ∗ ⌜S'' = S⌝)) S' }> $$ [Hrst]
        · iauintro
          unfold atomic_acc
          iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑srvClusterN from
            Std.LawfulSet.empty_subset)
          iintro Hclose
          isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
          iexists S
          isplitl [Hrst]
          · isplitl [Hrst]
            · iexact Hrst
            · ipureintro; exact Hhold.holds
          isplit
          · iintro ⟨H, -⟩
            imod Hclose with -
            imodintro
            iexact H
          · iintro H
            imod Hclose with -
            imodintro
            iframe H
            ipureintro; rfl
        -- (2026-11-22) the update with the crash token (`restartAu_nc`)
        ihave Hau := restartAu_nc _ _ _ _ _ $$ Hau
        iapply wp_fupd
        wp_apply (wp_RestartNode γr γr.cl srvClusterN bv.config' cv lok
            ⟨go.GoType.PointerType MemoryStorage.ty, #bv.storage'⟩ σ cs a m
            (fun S'' => iprop(raftState γr.cl cv.ID' S'' ∗ ⌜S'' = S⌝)) Q
            SV hValid Hcfg.valid Hcfg.logger Hcfg.storage Hcfg.inflight Hcfg.noForwarding
            Hcfg.readOnly Hcfg.ccValidation Hcfg.sizes Hcfg.noAsync (fun _ => Hcfg.maxMsg)
            (Or.inl (by rw [Hcfg.applied]; rfl)) (by rw [Hcfg.applied]; simpa using Hba) (Nat.le_trans Hac σ.commit_le_rcommit)
            (Nat.le_trans Hboot σ.commit_le_rcommit) Hcs Hnsm
            Hcfg.traceLogger HtrC x)
          $$ [Hc Hbs Hvac Hau]
          as %nd ⟨%n', %S', %l, %K, %Hnd, #Hnode, #Hl, %Hll, %-, Hdrv, Hncfg, Hrun, #Hpin, #Harm, #Hst0, Hrst, HQ⟩
        · iframe #; iframe Hc Hvac Hau
          -- (2026-12-04, raft boot-pending) the configuration view: `rnBootPre`'s own (restartwalk G3, 2026-12-11), framed
          rw [Hcfg.applied]
          iExactEq Hbs; rfl
        subst Hnd
        -- (P5) the crash-aware durability at the restart's view (the isolated restart step)
        icases Hrst with ⟨Hrst, %HSS⟩
        subst HSS
        iunfold rnBootWal at Hwal
        icases Hwal with ⟨⟨%γsh, %γwa, %md, %krd, Hwr, #Hacc⟩, %Hvw, #Hwc, #Hwl0, #Hwd⟩
        imod hRestartAlloc γr cv.ID' x sdK hw σ S' _ γsh γwa md iprop(True) krd Hvw Hboot $$ Hwr Hacc [] Hwc Hwd Hwl0 Hrst
          with ⟨%νk, %Hνk, #Hdur, Hwv, Hwst, Hwap, #Hwlb, -, Hwtk⟩
        · imodintro; itrivial
        -- (I-W; v6 §2.2 step 2 phase 2) the boot-bit guard, `True` here
        ihave #Hbcν : □ νk.bc $$ []
        · rw [Hνk.2.2.2.2.2.1]; imodintro; itrivial
        imodintro
        (try wp_auto)
        isplitr
        · itrivial
        iexists n', K, out
        simp only [RNBoot.seedRuns]
        iframe terms Hseed n b configB storageB peersB Hpeers Hnode Hrun Hpin HQ
        isplitl [Hdrv Hncfg]
        · simp only [rnBootPost]
          iexists l
          iframe Hl Hncfg Hst0
          isplitr
          · ipureintro; rw [Hll, Hcfg.applied]; simp
          -- (2026-11-29) the records' commit is at least their base (`StorageHoldsHF`): raft restarts at
          -- their own hard state (2026-11-30: with `S`'s term and vote, the records', `rhsAt_of_tv`)
          iExactEq Hdrv
          rw [StorContents.rhsAt_of_tv Hhold.2.2.2.1 Hhold.2.2.2.2.1, StorContents.rhs_of_le σ Hhold.2.2.2.2.2.1]
          rfl
        iexists νk
        simp only [RNBoot.view, RNBoot.isFresh, rnBootOwn]
        iframe Hdur Hbcν Hwv Hwst Hwap Hwlb
        isplitr
        · ipureintro; exact ⟨Hνk.2.2.1, Hνk.2.1⟩
        rw [Hνk.1]
        simp only [rnBootKeep]
        iframe Hwtk Harm
  (try wp_auto)
  -- `raftStatus = n.Status` under `raftStatusMu`
  iunfold rnRaftStatusOk at Hrs
  icases Hrs with ⟨%γHrs, #Hrs⟩
  wp_apply sync.Mutex.wp_Lock _ (globalAddr raftStatusMu)
    iprop(∃ f : GoFunc, globalAddr raftStatus ↦ f) $$ [$Hrs] as ⟨Hlocked, ⟨%f0, Hf⟩⟩
  (try wp_auto)
  wp_apply sync.Mutex.wp_Unlock _ (globalAddr raftStatusMu)
    iprop(∃ f : GoFunc, globalAddr raftStatus ↦ f) $$ [Hlocked Hf]
  · iframe #; iframe Hlocked; inext; iexists _; iexact Hf
  (try wp_auto)
  -- the `isIDRemoved` closure over `cl.IsIDRemoved`
  wp_func_lits
  (try wp_auto)
  ipersist cl
  -- `serverstorage.NewStorage(b.lg, wal, ss)`
  ihave #Hns := hNewStorage $$ Hpkgs
  iunfold rnNewStorageOk at Hns
  subst HwalW
  wp_apply Hns $$ %bv.lg' %ss %sd %hw [] as %st ⟨#Hst, Hrd1, Hrd2⟩
  · iexact Hssi
  (try wp_auto)
  -- `newRaftNode(cfg)`
  wp_apply (wp_newRaftNode E γr cv.ID' nn pre bv.storage' γs K νk ss
    (raftNodeConfig.mk view bv.lg' _ (interface.mkOk (go.GoType.PointerType node.ty) #nn.loc) bv.storage' st
      bv.heartbeat' GoInterface.nil) bt.a0 bt.t0 bt.P bt.commit0 bt.snap0 k0) $$ []
    as %r ⟨%γw0, %Hγw, Hbuilt⟩
  · iframe #
    ipureintro; exact ⟨Hhb, bt.P_prefix⟩
  -- (d6 (3b) step 2) the wrapper's names with the caller's own-snapshot evidence `sdO` (`newRaftNode`
  -- claims nothing of `sdo`, and nothing it gives reads it)
  ihave Hbuilt : rnBuilt E { γw0 with sdo := sdO } r
      (raftNodeConfig.mk view bv.lg' _ (interface.mkOk (go.GoType.PointerType node.ty) #nn.loc) bv.storage' st
        bv.heartbeat' GoInterface.nil) bt.P $$ [Hbuilt]
  · iExactEq Hbuilt; rfl
  replace Hγw : _ := (show ∀ γ : RNNames GF, γ = { γw0 with sdo := sdO } →
      (γ.node = γr ∧ γ.id = cv.ID' ∧ γ.nl = nn ∧ γ.pre = pre ∧ γ.ms = bv.storage' ∧ γ.γs = γs ∧
        γ.key = K ∧ γ.walK = νk ∧ γ.ss = ss ∧ γ.a0 = bt.a0 ∧ γ.t0 = bt.t0 ∧ γ.commit0 = bt.commit0 ∧
        γ.snap0 = bt.snap0 ∧ γ.k0 = k0) ∧ γ.sdo = sdO from by
    rintro γ rfl; exact ⟨Hγw, rfl⟩) _ rfl
  generalize hγw : ({ γw0 with sdo := sdO } : RNNames GF) = γw at Hγw ⊢
  obtain ⟨Hγw, Hγsdo⟩ := Hγw
  (try wp_auto)
  ihave Hb : b ↦{dq} bv $$ [lgB heartbeatB peersB configB storageB]
  · iapply typedPointsto_combine _ _ _ Hbnn
    simp only [TypedPointsto.typedPointstoDef, named]
    iframe
  iapply HΦ
  iexists nn, γw, _, st, view
  isplitr
  · ipureintro
    obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, h8', h9, h10⟩ := Hγw
    refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_, Hγsdo, h8', h9, h10⟩
    · simp only [RNNames.wal, h8]; exact Hνk.1
    · rw [h8]; exact Hνk.2
  obtain ⟨-, -, -, -, -, -, hkey, hwal, hss, -⟩ := Hγw
  subst hkey
  have hwh : γw.wal.h = hw := by simp only [RNNames.wal, hwal]; exact Hνk.1
  ihave #Hst' : isWalStorage st γw.wal.h γw.ss $$ []
  · rw [hwh, hss]; iexact Hst
  ihave Hrd1' : walStorRd st γw.wal.h $$ [Hrd1]
  · rw [hwh]; iexact Hrd1
  ihave Hrd2' : walStorRd st γw.wal.h $$ [Hrd2]
  · rw [hwh]; iexact Hrd2
  -- (P5) the crash-aware durability at the wrapper's names
  ihave #Hdur' : rnDurInvK γr cv.ID' γw.walK hw $$ []
  · rw [hwal]; iexact Hdur
  ihave #Harm' : nodeArm nn γr.cl γw.walK.x $$ []
  · rw [hwal]; iexact Harm
  ihave #Hbc' : □ γw.walK.bc $$ []
  · rw [hwal]; iexact Hbcν
  ihave Hwtok : token γw.wal.app ∗ walCommitLb γw.wal (bt.view γr).l $$ [Hwap]
  · simp only [RNNames.wal]; rw [hwal]; iframe Hwap Hwlb
  icases Hwtok with ⟨Hwap', #Hwlb'⟩
  ihave Hown' : rnBootOwn γr cv.ID' γw.walK bt ln $$ [Hown]
  · rw [hwal]; iexact Hown
  iframe Hseed Hnode Hst' Hrd1' Hrd2' Hbuilt Hb Hpeers HQ Hrun Hpin Hbpost Hdur' Hbc' Harm' Hwap' Hwlb' Hown'
  -- the closure meets `isRNIDRemoved`
  iunfold isRNIDRemoved
  iintro !> %id' %Φ' !> - HΦ'
  (try wp_auto)
  iunfold rnClusterOk at Hcl
  wp_apply Hcl $$ %id' [] as %bb -
  iapply HΦ'
  first | itrivial | (ipureintro; trivial)

end proof

end EtcdGrove
end Perennial
