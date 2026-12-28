/- Lease RPCs after restart. Registration uses the original member address
while the handlers operate on this generation's lessor. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseGrantFloor
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseServeLiveLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.GrantReceiptLinked
public import Proof.go_etcd_io.etcd.client.v3.LeaseGrantServed
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseGrantBarrierRun
@[expose] public section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section served
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt netExt] [HasExt reflectExt]
variable [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions] [go_etcd_io.etcd.client.v3.Assumptions]

local instance grantPast_persistent (γ : GName) (k : KVNames) (P : List EntryModel) (id : w64) :
    Persistent (grantPast (GF := GF) γ k P id) := by
  unfold grantPast grantListingFloor
  infer_instance

set_option maxHeartbeats 2100000 in
theorem leaseEnts_active_at [HasExt reflectExt] (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (Γ : DistView) (mid : w64)
    (hk : kvCongr ρ.rd.kv Γ.kv) (hau : ρ.kv.au = false) (hn : Γ.kv.lm ≠ .none)
    (hP : leasePeersOk) (HL : srvLevels (GF := GF)) :
    ServesLeaseAt s E ρ Γ mid iprop(server.memberLeaseReady s E ρ.rd Γ.kv.lm ∗ serveLeaseLink Γ mid E) := by
  intro A sics regs sregs il im iu hA Hrb HT hnd
  iintro ⟨#Pv3, #Psrv, #HreqM, #HrdM, #HaLb, ⟨#Hready, #Hlink⟩, #Hb, #Hrp, #Hlu, #Hil, #Him, #Hiu⟩
  let γr := ρ.rd
  -- the one gRPC slot, a run's bundle with its level-0 token (as `kv_lease_served_core`)
  have h1 : srvRunBundle s E γr ⊢
      (client.etcdGrpcSlot s E γr) ∗ iprop(True) := by
    iintro H
    ihave H := (client.etcdGrpcSlot_bundle s E γr).1 $$ H
    iframe
  have h2 : (client.etcdGrpcSlot s E γr) ∗ iprop(True) ⊢
      srvRunBundle s E γr := by
    iintro ⟨H, -⟩
    iapply (client.etcdGrpcSlot_bundle s E γr).2
    iexact H
  -- (no-mode N3 m5a) the store runs, `.on γa`, kept disabled by `kvInv` at `au = false`
  ihave %hM := isServerReadM_authOn ρ.kv.au s E γr $$ HrdM
  ihave #Hauth := srvAuthAt_of_viewsM ρ.kv.au s E ρ γr $$ []
  · iframe #
  ihave %hNx : ⌜E.Nx = srvApi.kvNx γr⌝ $$ []
  · ihave #Hinvs : srvKVInvs E γr $$ []
    · iunfold isServerReadM at HrdM
      icases HrdM with ⟨%v, Hv⟩
      iunfold srvReadFieldsAtM at Hv
      icases Hv with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HU, -⟩
      iapply srvKVInvsM_onPart s E γr $$ HU
    iunfold srvKVInvs at Hinvs
    icases Hinvs with ⟨-, -, -, -, -, -, %h, -⟩
    ipureintro; rw [h]; rfl
  ihave #HaLL := srvAuthLeaseLb_of_server ρ.kv.au s E γr (Or.inr hM) $$ []
  · iframe #
  icases v3rpc.srvHeaderFacts_server ρ.kv.au s E ρ $$ HreqM with ⟨%cs, %ms, #Hhf⟩
  ihave #Hlr := server.memberLeaseReady_reader s E ρ.rd Γ.kv.lm $$ Hready
  ihave ⟨#Hlrd, #Hpool⟩ := server.memberLeaseAt_lessorRd s E Γ.kv.lm $$ Hlr
  ihave #HLR := v3rpc.raftLeaseRead_server s E ρ γr (mvcc.api.mvccLeases E.γ) cs ms HT
      (Nat.le_trans Hrb (Nat.pow_le_pow_right (by decide) (by decide))) hP $$ []
  · iframe #
  ihave #HRI : lease.lessorRdInv (mvcc.api.mvccLeases E.γ) $$ []
  · iunfold srvLessorRd at Hlrd
    icases Hlrd with ⟨%lp, -, #Hinv⟩
    iunfold lease.lessorInv at Hinv
    icases Hinv with ⟨-, -, -, #H⟩
    iexact H
  imod (lease.lessorLb_get (mvcc.api.mvccLeases E.γ) ⊤ (fun _ _ => CoPset.mem_full)) $$ HRI with ⟨%m0, #Hlb⟩
  ihave #Hlb0 := lease.lessorLb_le (mvcc.api.mvccLeases E.γ) 0 (Nat.zero_le _) $$ Hlb
  imod (authPubLbM_zero (GF := GF) E.authMode) with #Hpub
  iunfold etcdstart.grpcLeaseUp at Hlu
  icases Hlu with ⟨%ql, %pl, %lcid, %lmid, %HLr, #Hql, #Hlat⟩
  ihave #Hil' := Hil $$ %v3rpc.learnerReqOk
  ihave #Him' := Him $$ %v3rpc.learnerReqOk
  cases hm : Γ.kv.lm with
  | none => contradiction
  | mono =>
    have hm' : ρ.rd.kv.lm = .mono := hk.2.2.2.2.2.2.2.2.1.trans hm
    have hlg : ρ.rd.kv.lg = true := by rw [KVNames.lg_eq, hm']; decide
    let G : w64 × w64 → w64 → IProp GF :=
      fun _ id => iprop(∃ i : Nat, lease.leaseGrantedAt (Γ.ls mid) i id)
    ihave #HGL := v3rpc.lessorGrantOkReceipt_server G s E ρ γr iprop(client.etcdRunSlot s E γr ∗ levelTok 0)
        hlg (fun _ => True) (fun _ _ h => by rw [hm'] at h; cases h) $$ []
    · iframe #
      isplitr
      · iintro !>; imodintro; iunfold idCred; ipureintro; exact Hrb
      isplitr
      · iintro !> %m -
        iapply grantObserve_mono s E ρ Γ mid hk hm m $$ [$HrdM $Hlink]
      iintro !> ⟨HR, Ht⟩
      unfold client.etcdRunSlot
      icases HR with ⟨Hlt, Hst, Hlg, Hrr, Hrd⟩
      iframe Hlt Hrd
      iintro ⟨Hlt, Hrd⟩
      iframe
    ihave #Hlms := client.etcd_leaseGrantMethodsOkAt G pl ql s A lcid lmid E ρ γr il im iu
        hA hau hNx rfl $$ []
    · iframe #
      iapply client.quotaRaiseOk_kvSlot s E ρ γr
      iframe #
      iintro !>; imodintro; iunfold idCred; ipureintro; exact Hrb
    ihave #Hks := client.srvRunOks_of_slot s E γr [il, im, iu]
        (client.etcdGrpcSlot s E γr) iprop(True) h1 h2 HL
        (client.etcdLeaseGrantMethodsAt G ql E γr) $$ []
    · iframe #
    simp only [client.etcdLeaseGrantMethodsAt, pbLeaseGrantRequestT, pbLeaseGrantResponseT,
      pbLeaseLeasesRequestT, pbLeaseLeasesResponseT, pbLeaseTimeToLiveRequestT,
      pbLeaseTimeToLiveResponseT]
    ihave ⟨#HT1, #Hks⟩ := BigSepL.bigSepL_cons.1 $$ Hks
    ihave ⟨#HL1, #Hks⟩ := BigSepL.bigSepL_cons.1 $$ Hks
    ihave ⟨#HG1, -⟩ := BigSepL.bigSepL_cons.1 $$ Hks
    simp only [serveLeaseLink, server.memberLeaseAt, hm, reduceCtorEq, ↓reduceIte]
    icases Hlr with ⟨%σ₀, #Hli⟩
    icases Hlink with ⟨#Hstable, #Hlive, -⟩
    ihave #Hmode := lease.srvInvAt_mode s E .mono σ₀ $$ Hli
    ihave #HL2 := leaseview.leasesRun_mono (Γ.ls mid) Γ.kv (mvcc.api.mvccLeases E.γ) ql [il, im, iu] hm $$ []
    · iframe Hstable Hlive
      isplitr
      · iExactEq Hmode; rfl
      iexact HL1
    imod leaseview.stable_zero (Γ.ls mid) Γ.kv $$ Hstable with #HlbS
    imodintro
    iintro !> %name %ent %he
    obtain ⟨he, hka⟩ := he
    iapply (leaseEnts_mono (EM := v3rpc.etcdModelOfServer E γr false) (Γ.ls mid) ql
      [il, im, iu] sics regs sregs HLr hnd Γ.kv γr.kv hk name ent he hka)
    imodintro
    iframe HlbS HL2
    isplitr
    · iexact HT1
    iExactEq HG1; rfl
  | revocable =>
    have hm' : ρ.rd.kv.lm = .revocable := hk.2.2.2.2.2.2.2.2.1.trans hm
    ihave #HR0 := client.etcd_leaseRevokeRun pl ql s A lcid lmid E ρ γr il im iu rfl hNx hau hm' Hrb HL $$ []
    · iframe #
    ihave #HR := revokeRun_of_member ql [il, im, iu] E γr Γ.kv hk $$ HR0
    have hlg : ρ.rd.kv.lg = true := by rw [KVNames.lg_eq, hm']; decide
    let G : w64 × w64 → w64 → IProp GF :=
      fun m id => iprop(∃ (i : Nat) (l : Loc), lease.leaseLiveFrom (Γ.ls mid) i id l ∗ lease.leaseReqIs (Γ.ls mid) id m.1)
    ihave #HGL := v3rpc.lessorGrantOkReceipt_server G s E ρ γr iprop(client.etcdRunSlot s E γr ∗ levelTok 0)
        hlg (fun m => m.2 = W64 0) (fun _ h _ => h) $$ []
    · iframe #
      isplitr
      · iintro !>; imodintro; iunfold idCred; ipureintro; exact Hrb
      isplitr
      · iintro !> %m -
        iapply grantObserve_live s E ρ Γ mid hk hm m $$ [$HrdM $Hlink]
      iintro !> ⟨HR, Ht⟩
      unfold client.etcdRunSlot
      icases HR with ⟨Hlt, Hst, Hlg, Hrr, Hrd⟩
      iframe Hlt Hrd
      iintro ⟨Hlt, Hrd⟩
      iframe
    ihave #Hlms := client.etcd_leaseGrantLiveMethodsOkAt G pl ql s A lcid lmid E ρ γr il im iu
        hA hau hNx rfl $$ []
    · iframe #
      iapply client.quotaRaiseOk_kvSlot s E ρ γr
      iframe #
      iintro !>; imodintro; iunfold idCred; ipureintro; exact Hrb
    ihave #Hks := client.srvRunOks_of_slot s E γr [il, im, iu]
        (client.etcdGrpcSlot s E γr) iprop(True) h1 h2 HL
        (client.etcdLeaseGrantLiveMethodsAt G ql s E γr) $$ []
    · iframe #
    simp only [client.etcdLeaseGrantLiveMethodsAt, pbLeaseGrantRequestT, pbLeaseGrantResponseT,
      pbLeaseLeasesRequestT, pbLeaseLeasesResponseT, pbLeaseTimeToLiveRequestT,
      pbLeaseTimeToLiveResponseT]
    ihave ⟨#HT1, #Hks⟩ := BigSepL.bigSepL_cons.1 $$ Hks
    ihave ⟨#HL1, #Hks⟩ := BigSepL.bigSepL_cons.1 $$ Hks
    ihave ⟨#HG1, -⟩ := BigSepL.bigSepL_cons.1 $$ Hks
    -- Each grant caller can supply its own log bound. All resources shared
    -- across invocations are persistent, including the bound itself.
    ihave #Hpast : iprop(□ ∀ P : List EntryModel, (⌜P = []⌝ ∨ monoListLbOwn Γ.kv.rlog P) -∗
        grantRun ql [il, im, iu] (GrpcSpec.md (leaseRightPre γr.kv
          (etcdLeaseGrantSpecGR (EM := v3rpc.etcdModelOfServer E γr false)
            (fun _ id => grantPast (Γ.ls mid) Γ.kv P id) (fun m => m.2 = W64 0))))) $$ []
    · iintro !> %P #HP
      let G : w64 × w64 → w64 → IProp GF := fun _ id => grantPast (Γ.ls mid) Γ.kv P id
      ihave #HGL := v3rpc.lessorGrantOkReceipt_server G s E ρ γr iprop(client.etcdRunSlot s E γr ∗ levelTok 0)
          hlg (fun m => m.2 = W64 0) (fun _ h _ => h) $$ []
      · iframe #
        isplitr
        · iintro !>; imodintro; iunfold idCred; ipureintro; exact Hrb
        isplitr
        · iintro !> %m -
          iapply grantObserve_past s E ρ Γ mid hk hm P m $$ [$HrdM $Hlink $HP]
        iintro !> ⟨HR, Ht⟩
        unfold client.etcdRunSlot
        icases HR with ⟨Hlt, Hst, Hlg, Hrr, Hrd⟩
        iframe Hlt Hrd
        iintro ⟨Hlt, Hrd⟩
        iframe
      ihave #Hlms := client.etcd_leaseGrantLiveMethodsOkAt G pl ql s A lcid lmid E ρ γr il im iu
          hA hau hNx rfl $$ []
      · iframe #
        iapply client.quotaRaiseOk_kvSlot s E ρ γr
        iframe #
        iintro !>; imodintro; iunfold idCred; ipureintro; exact Hrb
      ihave #Hks := client.srvRunOks_of_slot s E γr [il, im, iu]
          (client.etcdGrpcSlot s E γr) iprop(True) h1 h2 HL
          (client.etcdLeaseGrantLiveMethodsAt G ql s E γr) $$ []
      · iframe #
      simp only [client.etcdLeaseGrantLiveMethodsAt, pbLeaseGrantRequestT, pbLeaseGrantResponseT,
        pbLeaseLeasesRequestT, pbLeaseLeasesResponseT, pbLeaseTimeToLiveRequestT,
        pbLeaseTimeToLiveResponseT]
      ihave ⟨-, #Hks⟩ := BigSepL.bigSepL_cons.1 $$ Hks
      ihave ⟨-, #Hks⟩ := BigSepL.bigSepL_cons.1 $$ Hks
      ihave ⟨#HG1, -⟩ := BigSepL.bigSepL_cons.1 $$ Hks
      iExactEq HG1; rfl
    iunfold server.memberLeaseReady at Hready
    simp only [ite_true]
    icases Hready with ⟨-,#Htag⟩
    ihave #HL2 := leaseview.leasesRun_live s E ρ Γ mid ql [il, im, iu] hk hm $$ []
    · iframe HrdM Hlink Htag HRI; iexact HL1
    simp only [serveLeaseLink, hm, reduceCtorEq, ↓reduceIte]
    icases Hlink with ⟨#Hstable,-⟩
    imod leaseview.stable_zero (Γ.ls mid) Γ.kv $$ Hstable with #HlbS
    imodintro
    iintro !> %name %ent %he
    obtain ⟨he, hka⟩ := he
    iapply (leaseEnts_rev_at (EM := v3rpc.etcdModelOfServer E γr false) (Γ.ls mid) (mvcc.api.mvccLeases E.γ)
      (leaseTTLRow s (mvcc.api.mvccLeases E.γ)) ql [il, im, iu] sics regs sregs HLr hnd name ent Γ.kv γr.kv hk he hka)
    imodintro
    iframe HlbS Hlb0 HL2 HR
    isplitr
    · iexact HT1
    iapply grantRun_both (EM := v3rpc.etcdModelOfServer E γr false)
      (Γ.ls mid) Γ.kv γr.kv hk
    isplitr
    · iExactEq HG1; rfl
    iexact Hpast

/-- **A restarted member's lease readiness gives the keep-alive entry's facts** (`KaReadyAt`, #101 item 2,
2026-12-21): outside mode `none` its lease part is `lease.srvInvAt`, which holds the lessor's reader side and the
peers' round tripper. -/
theorem kaReadyAt_memberLeaseReady (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (Γ : DistView) (mid : w64) :
    KaReadyAt (GF := GF) s E Γ iprop(server.memberLeaseReady s E ρ.rd Γ.kv.lm ∗ serveLeaseLink Γ mid E) := by
  intro hrev
  rw [hrev]
  iintro ⟨#Hready, -⟩
  ihave #Hla := server.memberLeaseReady_reader s E ρ.rd .revocable $$ Hready
  ihave ⟨#Hlrd, #Hpool⟩ := server.memberLeaseAt_lessorRd s E .revocable $$ Hla
  iframe Hlrd Hpool
  iunfold server.memberLeaseAt at Hla
  simp only [reduceCtorEq, ↓reduceIte]
  icases Hla with ⟨%σ₀, #Hinv⟩
  iapply lease.srvInvAt_peerRt s E .revocable σ₀ $$ Hinv
