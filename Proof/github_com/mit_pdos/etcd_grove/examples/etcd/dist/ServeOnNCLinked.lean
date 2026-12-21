/- Lean-first (no Rocq counterpart).

**`Serve_dist.specOnN`, proved** (#98 srvd-on2, 2026-12-19): the auth-on `Serve` of a member that never crashes,
at `Serve_dist.specN`'s slots, over the TTL contract `leaseTimeToLive.specPeer` (narrow R1, 2026-12-21; until then
under `leasePeersOk`). The crash line's proof (`crash/m1/AuthRegistrationLinked.lean`
`Serve_dist.servesOnAt`, `crash/m1/AuthServerLinked.lean` `Serve_dist.specAtOn_live`) at a member whose auth names
are the view's (`memberUpOnL … (Γ.au mid)`): the entries' runs by the crash line's lemmas with their bridge
abstracted (`authKVRuns_of_conv`, `authLeaseRuns_of_convP`, `authAdminRuns_of_conv`, `watchEnt_of_conv`), each
conversion at the view directly (the `_M` lemmas of `AuthOn*.lean`, at `memberView Γ (Γ.au mid)`, which is `Γ` at
`mid`); `R1Upd` from the member's token registry (`tokRegistry_R1Upd`, `memberUpOnL`'s P1), the KV names' ties from the
KV invariant (`kvInvOn_rlog`, `kvInvOn_c0`), the lessor's reader side from `srvLeaseRdN`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeOnNC
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthRegistrationLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeDistOffLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.TokIssuerCommitted

@[expose] public section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2600000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist
open Iris Iris.BI Iris.ProofMode Net authon go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt] [ExtSemantics netExt]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
variable [go_etcd_io.etcd.client.v3.Assumptions]

/-! ## The entries' conversions at the view -/

/-- Range: `etcdRangeSpecVOn_M'` at the member's view `memberView Γ (Γ.au mid)`. -/
theorem rangeRun_NC (hrb : receiptBound GF ≤ 2 ^ 62) (T : IProp GF) [Persistent T]
    (s : Loc) (E : apply.AEnv GF) (r : ReadNames) (cid mid mid' : w64) (Γ : DistView)
    (hM : E.authMode = .on (Γ.au mid))
    (hk : kvCongr r.kv Γ.kv) (hh : r.kv.hist = Γ.kv.hist) (hr : r.raft.raft.log = Γ.kv.rlog)
    (mh : val) (srv : GoInterface) (ics : List GoFunc) :
    iprop(memberWV T (memberView Γ (Γ.au mid)) mid' ∗ isServerReadM true s E r) ∗
      grpcRunOkMd mh srv ics (client.etcdRangeSpecOn T E r cid mid') ⊢
      grpcRunOkMd (Req := pbRangeRequest) (Rep := pbRangeResponse) mh srv ics (etcdRangeSpecVOn Γ mid) :=
  grpcRunOkMd_reply mh srv ics _ _ _ false fun md o Φ Ψe =>
    (show iprop(memberWV T (memberView Γ (Γ.au mid)) mid' ∗ isServerReadM true s E r) ∗
        etcdRangeSpecVOn Γ mid md o Φ Ψe ⊢
        memberWV T (memberView Γ (Γ.au mid)) mid' ∗ isServerReadM true s E r ∗
          etcdRangeSpecVOn (memberView Γ (Γ.au mid)) mid' md o Φ Ψe by
      iintro ⟨⟨#H1, #H2⟩, H3⟩
      iframe H1 H2
      iExactEq H3; rfl).trans
    (etcdRangeSpecVOn_M' hrb T s E r cid mid' (memberView Γ (Γ.au mid)) hM hk hh hr md o Φ Ψe)

/-- Txn: `etcdTxnSpecVOn_M'` at the member's view. -/
theorem txnRun_NC (hrb : receiptBound GF ≤ 2 ^ 62) (T : IProp GF) [Persistent T]
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (r : ReadNames) (cid mid mid' : w64) (Γ : DistView)
    (hM : E.authMode = .on (Γ.au mid))
    (hk : kvCongr ρ.kv Γ.kv) (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (hkr : kvCongr r.kv Γ.kv) (hhr : r.kv.hist = Γ.kv.hist) (hrr : r.raft.raft.log = Γ.kv.rlog)
    (mh : val) (srv : GoInterface) (ics : List GoFunc) :
    iprop(memberWV T (memberView Γ (Γ.au mid)) mid' ∗ isServerReadM true s E r) ∗
      grpcRunOkMd mh srv ics (client.etcdTxnSpecOn T E ρ r cid mid') ⊢
      grpcRunOkMd (Req := pbTxnRequest) (Rep := pbTxnResponse) mh srv ics (etcdTxnSpecVOn Γ mid) :=
  grpcRunOkMd_reply mh srv ics _ _ _ false fun md t Φ Ψe =>
    (show iprop(memberWV T (memberView Γ (Γ.au mid)) mid' ∗ isServerReadM true s E r) ∗
        etcdTxnSpecVOn Γ mid md t Φ Ψe ⊢
        memberWV T (memberView Γ (Γ.au mid)) mid' ∗ isServerReadM true s E r ∗
          etcdTxnSpecVOn (memberView Γ (Γ.au mid)) mid' md t Φ Ψe by
      iintro ⟨⟨#H1, #H2⟩, H3⟩
      iframe H1 H2
      iExactEq H3; rfl).trans
    (etcdTxnSpecVOn_M' hrb T s E ρ r cid mid' (memberView Γ (Γ.au mid)) hM hk hh hr hkr hhr hrr md t Φ Ψe)

/-- LeaseGrant: `etcdLeaseGrantSpecVOn_M` at the view, the reply's continuation under an update. -/
theorem leaseGrantRun_NC (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames) (γl : GName)
    (Γ : DistView) (mid : w64) (hM : E.authMode = .on (Γ.au mid))
    (hk : kvCongr ρ.kv Γ.kv) (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (mh : val) (srv : GoInterface) (ics : List GoFunc) :
    memberWV T Γ mid ∗ grpcRunOkMd mh srv ics (client.etcdLeaseGrantSpecOn T E ρ γl) ⊢
      grpcRunOkMd (Req := pbLeaseGrantRequest) (Rep := pbLeaseGrantResponse) mh srv ics
        (etcdLeaseGrantSpecVOn Γ mid) := by
  exact grpcRunOkMd_reply mh srv ics _ _ _ false fun md id Φ Ψe =>
    (show memberWV T Γ mid ∗ etcdLeaseGrantSpecVOn Γ mid md id Φ Ψe ⊢
        memberWV T Γ mid ∗ etcdLeaseGrantSpecVOn Γ mid md id (fun m => iprop(|={⊤}=> Φ m)) Ψe by
      iintro ⟨#Hw, H⟩
      iframe Hw
      iunfold etcdLeaseGrantSpecVOn at H
      icases H with ⟨#HΨe, %hz, %n, #Hn, %Q, %L₀, #HL0, Hau, Hk⟩
      iunfold etcdLeaseGrantSpecVOn
      iframe HΨe
      isplitr
      · ipureintro; exact hz
      iexists n; iframe Hn
      iexists Q, L₀; iframe HL0 Hau
      iintro %m %hid Hq Hchk
      imodintro
      iapply Hk $$ %m %hid Hq Hchk).trans
    ((etcdLeaseGrantSpecVOn_M T E ρ γl Γ mid hM hk hh hr md id (fun m => iprop(|={⊤}=> Φ m)) Ψe
      (fun _ => by iintro H; imod H with H; iexact H)).trans Iris.fupd_intro)

/-- LeaseRevoke: `etcdLeaseRevokeSpecVOn_M` at the view, the reply's continuation under an update. -/
theorem leaseRevokeRun_NC (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (Γ : DistView) (mid : w64) (hM : E.authMode = .on (Γ.au mid))
    (hk : kvCongr ρ.kv Γ.kv) (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (mh : val) (srv : GoInterface) (ics : List GoFunc) :
    memberWV T Γ mid ∗ grpcRunOkMd mh srv ics (client.etcdLeaseRevokeSpecOn T E ρ) ⊢
      grpcRunOkMd (Req := pbLeaseRevokeRequest) (Rep := pbLeaseRevokeResponse) mh srv ics
        (etcdLeaseRevokeSpecVOn Γ mid) := by
  exact grpcRunOkMd_reply mh srv ics _ _ _ false fun md id Φ Ψe =>
    (show memberWV T Γ mid ∗ etcdLeaseRevokeSpecVOn Γ mid md id Φ Ψe ⊢
        memberWV T Γ mid ∗ etcdLeaseRevokeSpecVOn Γ mid md id (fun m => iprop(|={⊤}=> Φ m)) Ψe by
      iintro ⟨#Hw, H⟩
      iframe Hw
      iunfold etcdLeaseRevokeSpecVOn at H
      icases H with ⟨#HΨe, %n, #Hn, %Q, %L₀, #HL0, Hau, Hk⟩
      iunfold etcdLeaseRevokeSpecVOn
      iframe HΨe
      iexists n; iframe Hn
      iexists Q, L₀; iframe HL0 Hau
      iintro %m Hq Hchk
      imodintro
      iapply Hk $$ %m Hq Hchk).trans
    ((etcdLeaseRevokeSpecVOn_M T E ρ Γ mid hM hk hh hr md id (fun m => iprop(|={⊤}=> Φ m)) Ψe
      (fun _ => by iintro H; imod H with H; iexact H)).trans Iris.fupd_intro)

/-- LeaseLeases: `etcdLeaseLeasesSpecVOn_M` at the view, at a lessor lower bound of the reader's invariant. -/
theorem leaseLeasesRun_NC (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (γl : GName)
    (Γ : DistView) (mid : w64) (hM : E.authMode = .on (Γ.au mid))
    (mh : val) (srv : GoInterface) (ics : List GoFunc) :
    iprop(memberWV T Γ mid ∗ lease.lessorRdInv γl) ∗ grpcRunOkMd mh srv ics (client.etcdLeaseLeasesSpecMd T E γl) ⊢
      grpcRunOkMd (Req := pbLeaseLeasesRequest) (Rep := pbLeaseLeasesResponse) mh srv ics
        (etcdLeaseLeasesSpecVOn Γ mid) := by
  exact grpcRunOkMd_reply mh srv ics _ _ _ false fun md u Φ Ψe =>
    (show iprop(memberWV T Γ mid ∗ lease.lessorRdInv γl) ∗ etcdLeaseLeasesSpecVOn Γ mid md u Φ Ψe ⊢
        |={⊤}=> ∃ j, memberWV T Γ mid ∗ lease.lessorLb γl j ∗ etcdLeaseLeasesSpecVOn Γ mid md u Φ Ψe by
      iintro ⟨⟨#Hw, #Hri⟩, H⟩
      imod lease.lessorLb_get γl ⊤ (fun _ _ => CoPset.mem_full) $$ Hri with ⟨%j, #Hj⟩
      imodintro
      iexists j
      iframe Hw Hj H).trans
    (Iris.fupd_mono (Iris.BI.exists_elim fun j => etcdLeaseLeasesSpecVOn_M T E γl Γ mid hM j md u Φ Ψe))

/-- LeaseTimeToLive: `etcdLeaseTTLSpecVOn_M` at the view, at a lessor lower bound of the reader's invariant. -/
theorem leaseTTLRun_NC (T R : IProp GF) [Persistent T] (E : apply.AEnv GF) (γl : GName)
    (Γ : DistView) (mid : w64) (hM : E.authMode = .on (Γ.au mid))
    (mh : val) (srv : GoInterface) (ics : List GoFunc) :
    iprop(memberWV T Γ mid ∗ lease.lessorRdInv γl) ∗ grpcRunOkMd mh srv ics (client.etcdLeaseTTLSpecMd T R E γl) ⊢
      grpcRunOkMd (Req := pbLeaseTimeToLiveRequest) (Rep := pbLeaseTimeToLiveResponse) mh srv ics
        (etcdLeaseTTLSpecVOn Γ mid) := by
  exact grpcRunOkMd_reply mh srv ics _ _ _ false fun md req Φ Ψe =>
    (show iprop(memberWV T Γ mid ∗ lease.lessorRdInv γl) ∗ etcdLeaseTTLSpecVOn Γ mid md req Φ Ψe ⊢
        |={⊤}=> ∃ j, memberWV T Γ mid ∗ lease.lessorLb γl j ∗ etcdLeaseTTLSpecVOn Γ mid md req Φ Ψe by
      iintro ⟨⟨#Hw, #Hri⟩, H⟩
      imod lease.lessorLb_get γl ⊤ (fun _ _ => CoPset.mem_full) $$ Hri with ⟨%j, #Hj⟩
      imodintro
      iexists j
      iframe Hw Hj H).trans
    (Iris.fupd_mono (Iris.BI.exists_elim fun j => etcdLeaseTTLSpecVOn_M T R E γl Γ mid hM j md req Φ Ψe))

/-- Authenticate: `authnRun_live` at a member whose auth names are the view's (no bridge). -/
theorem authnRun_NC (Γ : DistView) (mid : w64) (mh : val) (srv : GoInterface) (ics : List GoFunc) :
    R1Upd (Γ.au mid) Γ.cl ∗ grpcRunOkMd mh srv ics (client.etcdAuthenticateSpecPMd (Γ.au mid)) ⊢
      grpcRunOkMd (Req := pbAuthenticateRequest) (Rep := pbAuthenticateResponse)
        mh srv ics (etcdAuthenticateSpecV Γ mid) := by
  refine grpcRunOkMd_reply _ _ _ _ _ _ true ?_
  intro md m Φ Ψe
  simp only [↓reduceIte]
  iintro ⟨#HR, H⟩
  imodintro
  change Iris.ProofMode.Entails' _ (client.etcdAuthenticateSpecWPMd (GF := GF) (Γ.au mid) md m
    (fun t => iprop(|={⊤}=> Φ t)) (fun d => iprop(|={⊤}=> Ψe d)))
  iunfold client.etcdAuthenticateSpecWPMd
  iunfold etcdAuthenticateSpecV at H
  icases H with ⟨#He, H⟩
  isplitr
  · iintro !> %d Hver
    by_cases h : d = go_etcd_io.etcd.cache.v3.authNotEnabledDesc
    · ihave Hv := Hver $$ %h
      imodintro; iapply He; iintro -; iexact Hv
    imodintro; iapply He; iintro %hd; contradiction
  iintro %t Hi ⟨%rev, Hpw⟩ %hp
  iunfold R1Upd at HR
  imod HR $$ %⊤ %t %m.1 %CoPset.subseteq_top Hi %hp with Htok
  ihave Hp := (passwordOkV_iff (Γ.au mid) m.1 rev).1 $$ Hpw
  imodintro
  iapply H $$ %t Htok [Hp]
  iexists rev; iexact Hp

/-! ## The table -/

/-- **The auth-on table at a member that never crashes** (`Serve_dist.servesOnAt` without the bridge): its
auth names are the view's (`E.authMode = .on (Γ.au mid)`), its R1 the member's (`R1Upd (Γ.au mid) Γ.cl`), its
lease part `srvLeaseRdN`, its place in the network its process fact. -/
theorem Serve_dist.servesOnNC [HasExt reflectExt]
    [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)]
    (s : Loc) (a : GoString) (ρ : ReqNames) (E : apply.AEnv GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (mid : w64) (Γ : DistView) (γn : NetNames GF)
    (gs : Loc) (lis : GoInterface) (cid mid' : w64) (R : v3rpc.WSrv GF)
    (hau : ρ.kv.au = true) (hM : E.authMode = .on (Γ.au mid))
    (hk : kvCongr ρ.rd.kv Γ.kv) (hh : ρ.rd.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0)
    (HL : srvLevels (GF := GF)) (Hms : v3rpc.ServerMethodSets)
    (wp_ttl : EtcdServer.leaseTimeToLive.specPeer (GF := GF) (hG := hG)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ srvAuthLb s E ∗
      srvRunPool s E ρ.rd ∗ srvRevokeBuilt s E ∗ srvServeFacts s E cfg ∗
      etcdstart.srvLeaseRdN s E Γ.kv.lm ∗ srvAuthStoreOn s E.authMode E.RD ∗
      □ (srvTLSId s -∗ False) ∗ R1Upd (Γ.au mid) Γ.cl ∗
      (∃ γd, srvProcOk γn s mid γd) ∗
      etcdstart.grpcUpMAt ρ.kv.au s E ρ ρ.rd none gs lis a cid mid' R ⊢ |={⊤}=>
    ∃ (c : GrpcSrvCfg GF) (svcs : List GoString),
      grpcSrvNew gs c.ics c.sics svcs c.regs c.sregs ∗ netListenerOpen lis a ∗ ⌜grpcSrvNodup c⌝ ∗
      grpcServes (etcdSvcOn (GF := GF) Γ mid) c.ics c.sics c.regs c.sregs := by
  have Hrb48 : receiptBound GF ≤ 2 ^ 48 := ReceiptBoundLe.le (GF := GF) (2 ^ 48)
  have Hrb62 : receiptBound GF ≤ 2 ^ 62 :=
    Nat.le_trans Hrb48 (Nat.pow_le_pow_right (by decide) (by decide))
  have Htb : threadBound GF ≤ 2 ^ 28 := ThreadBoundLe.le (GF := GF) (2 ^ 28)
  have HT : threadBound GF ≤ 2 ^ 30 - 1 := by omega
  have Htbr : threadBound GF ≤ Int.toNat sync.rwmutex.actualMaxReaders := by
    rw [sync.rwmutex.actualMaxReaders_unseal]; omega
  iintro ⟨#Pv3, #Psrv, #HreqM, #HrdM, #HaLb, #Hrp, #Hrev, #Hsf, #Hlr, #Hstore,
    #Htls, #Hupd, Hpc, Hup⟩
  let T : IProp GF := srvTLSId s
  let γl := mvcc.api.mvccLeases E.γ
  ihave #Hmem : memberWV T (memberView Γ (Γ.au mid)) mid' $$ []
  · iunfold memberWV; simp only [memberView]; iframe Htls Hupd
  ihave #Hmw : memberWV T Γ mid $$ []
  · iunfold memberWV; iframe Htls Hupd
  iunfold etcdstart.grpcUpMAt at Hup
  icases Hup with ⟨%C, %q, %p, %pw, %pa, %il, %im, %iu, %ims, %is, %svcs, %regs, %sregs, %HC, #Hcfg,
    Hgsn, #Hq, #Hkvs, #Has, #Hws, #Hil, #Him, #Hiu, #Hnr, #HilNR, #HimNR, #Hims, #His, -, -, -, Hlis, #Hlu, -⟩
  obtain ⟨hA, hE, Hkv, Hauth, Hwreg, hRs, hRE, hRw, -, hRm, hnd, hn⟩ := HC
  -- the member id: the process fact's and the configuration's
  icases Hpc with ⟨%γd, #Hproc⟩
  iunfold srvProcOk at Hproc
  icases Hproc with ⟨%l, %c, %st, %γ, -, -, #Hmid, -⟩
  ihave #Hcfg' := Hcfg
  iunfold v3rpc.grpcCfgOk at Hcfg'
  icases Hcfg' with ⟨-, -, -, -, -, -, -, -, -, #HmidC, -⟩
  ihave %hmid := typedPointsto_agree_wand _ _ _ _ _ $$ HmidC Hmid
  iunfold etcdstart.grpcLeaseUp at Hlu
  icases Hlu with ⟨%ql, %pl, %lcid, %lmid, %Hlease, #Hql, #Hpl⟩
  iunfold srvAuthStoreOn at Hstore
  icases Hstore with ⟨%stl, %cost, #Hast, #Hc, #Hauthn⟩
  ihave #Hbc := etcd_auth.bcryptCostOk_of_field auth.authStore.BcryptCost.wp_proof stl cost $$ Hc
  ihave #HrdT : isServerReadM true s E ρ.rd $$ []
  · rw [← hau]; iexact HrdM
  ihave #HreqT : isServerReqM true s E ρ $$ []
  · rw [← hau]; iexact HreqM
  ihave #⟨Hraft, -, -⟩ := isServerReadM_tie s E ρ.rd $$ HrdT
  ihave #Hpin : kvWlIsM ρ.kv.au ρ.kv none $$ []
  · rw [hau]; iunfold kvWlIsM; ipureintro; rfl
  ihave #HNR : iprop(□ (|==> idCred ρ.ids 1)) $$ []
  · iintro !>; imodintro; iunfold idCred; ipureintro; exact Hrb48
  ihave #Hleft := Hil $$ %v3rpc.learnerReqOk
  ihave #Hmiddle := Him $$ %v3rpc.learnerReqOk
  ihave #Hkva := client.kvServerAt_of_is p s C.A cid mid' C.n $$ Hkvs
  -- KV
  ihave #HkvRuns := authKVRuns_of_conv p q s E ρ cid mid C.n mid' il im iu hau HL Hrb62 Γ (Γ.au mid) hM hk hh hr
      iprop(memberWV T (memberView Γ (Γ.au mid)) mid' ∗ isServerReadM true s E ρ.rd)
      (by iintro ⟨#H, -⟩; iexact H)
      (fun mh srv ics => rangeRun_NC Hrb62 T s E ρ.rd cid mid mid' Γ hM hk hh hr mh srv ics)
      (fun mh srv ics => txnRun_NC Hrb62 T s E ρ ρ.rd cid mid mid' Γ hM hk hh hr hk hh hr mh srv ics) $$ []
  · isplitr
    · iframe Hmem HrdT
    iframe #
    isplitr
    · ipureintro; rw [hM]; simp
    rw [← hA]
    iexact Hkva
  -- Lease
  iunfold etcdstart.srvLeaseRdN at Hlr
  icases Hlr with ⟨-, #Hlrd, #Hpool, -, -⟩
  ihave #Hri : lease.lessorRdInv γl $$ []
  · ihave #Hlrd' := Hlrd
    iunfold srvLessorRd at Hlrd'
    icases Hlrd' with ⟨%lp, -, #Hinv⟩
    iunfold lease.lessorInv at Hinv
    icases Hinv with ⟨-, -, -, #Hri⟩
    iexact Hri
  ihave #HleaseRuns := authLeaseRuns_of_convP wp_ttl ql pl s C.A lcid lmid E ρ il im iu (Γ.au mid) Γ mid
      hk hM HL hau (by rw [hA]; rfl) HT Hrb62
      iprop(memberWV T Γ mid ∗ lease.lessorRdInv γl)
      (fun mh srv ics => (Iris.BI.sep_mono_left (by iintro ⟨#H, -⟩; iexact H)).trans
        (leaseGrantRun_NC T E ρ γl Γ mid hM hk hh hr mh srv ics))
      (fun mh srv ics => (Iris.BI.sep_mono_left (by iintro ⟨#H, -⟩; iexact H)).trans
        (leaseRevokeRun_NC T E ρ Γ mid hM hk hh hr mh srv ics))
      (fun mh srv ics => leaseLeasesRun_NC T E γl Γ mid hM mh srv ics)
      (fun mh srv ics => leaseTTLRun_NC T (leaseTTLRow s γl) E γl Γ mid hM mh srv ics) $$ []
  · isplitr
    · iframe Hmw Hri
    iframe #
  -- Auth
  ihave #Hadmin : memberAdmV T ρ (memberView Γ (Γ.au mid)) mid $$ []
  · iunfold memberAdmV; simp only [memberView]; iframe Htls Hupd Hraft
  ihave #HadminRuns := authAdminRuns_of_conv pa s E ρ ρ.rd mid il im iu
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.auth.authStore.ty, #stl⟩ (Γ.au mid) hM HL Γ hk hh hr hc
      (R1Upd (Γ.au mid) Γ.cl) (fun mh srv ics => authnRun_NC Γ mid mh srv ics) $$ []
  · iframe #
  ihave %hws := etcdstart.kv_wsIface_of_cfg s E cfg C $$ [$Hsf $Hcfg]
  imodintro
  iexists ⟨[il, im, iu], [ims, is], regs, sregs⟩, svcs
  iframe Hgsn Hlis
  isplitr
  · ipureintro; exact hnd
  iapply authTable_served Γ mid q ql pa [il, im, iu] [ims, is] regs sregs Hkv Hlease Hauth hnd
  iframe HkvRuns HleaseRuns HadminRuns
  iintro !>
  -- Watch
  have hRM : R.E.authMode = .on (Γ.au mid) := by rw [hRE]; exact hM
  iapply watchEnt_of_conv Γ mid (Γ.au mid) pw R ρ.rd [il, im, iu] ims is regs sregs
    hRM (hRm.trans hmid) hau (by rw [hRE, hRw]; exact hws) hk Hwreg hnd Htbr HL Hms Hrb62
    (memberWV (srvTLSId R.s) Γ mid)
    (fun mh srv sics => by
      iintro ⟨#Hm, #Hsat, Hrun⟩
      iapply (watchRun_NC Γ mid R (etcdstart.srvWOf R.E ρ.rd true) hRM mh srv sics)
      iframe Hm Hrun
      iExactEq Hsat; rfl)
  rw [hRs, hRE]
  iframe #

/-! ## `Serve` -/

/-- **`Serve_dist.specOnN`, proved** (see the file header), over the TTL contract `wp_ttl : leaseTimeToLive.specPeer`
(narrow R1, 2026-12-21: in place of the deployment's `leasePeersOk`). -/
theorem Serve_dist.specOnNP_holds [HasExt reflectExt] [_root_.Perennial.net.Assumptions]
    (wp_ttl : EtcdServer.leaseTimeToLive.specPeer (GF := GF) (hG := hG)) :
    Serve_dist.specOnN (GF := GF) (hG := hG) := by
  have wp_ServeAt : etcdstart.Serve.specAt (GF := GF) (hG := hG) :=
    etcdstart.Serve.wp_proofAt etcdstart.grpc.wp_KeepaliveEnforcementPolicy v3rpc.wp_Server
      (net.Listen.wp_proofProto _root_.Perennial.net.Listen.wp_proof) etcdstart.grpc.Server.wp_Serve
      client.grpcCfgOk_of_startedM_law_holds client.raftKV_serverM_law_holds
  intro hTB hRB π s a ρ E₀ lg γn mid Γ wl hA _
  wp_start_folded as ⟨Hz, %Hp, Hm, #HpinΓ, #Ha⟩
  obtain ⟨Hms, Hbuq, Hfit, HL, hk, hh, hcl⟩ := Hp
  have Htb : threadBound GF ≤ 2 ^ 28 := ThreadBoundLe.le (GF := GF) (2 ^ 28)
  have hwlE : kvWlIsM (GF := GF) Γ.auth Γ.kv wl = iprop(⌜wl = none⌝) := by rw [hA]; rfl
  ihave %hwl : iprop(⌜wl = none⌝) $$ []
  · rw [← hwlE]; iexact HpinΓ
  subst hwl
  iunfold etcdstart.memberUpOnL at Hm
  icases Hm with ⟨%E, %cfg, %γw, %Hpm, #Hpool, -, #Hrev, -, #HreqM, #HrdM, #Hlb, Hgo, Hlg, -, Hwb, #Hsf, Hbemu,
    Hpc, #Htls, #Hstore, #Hreg, #Hlr⟩
  obtain ⟨-, HEa, Hlg', Htos, Hwpi, -, Hmto⟩ := Hpm
  have hon : (AuthC.on (Γ.au mid)).isOn = true := rfl
  ihave #HreqT : isServerReqM true s E ({ ρ with wait := γw } : ReqNames) $$ []
  · rw [← hon]; iexact HreqM
  ihave #HrdT : isServerReadM true s E ρ.rd $$ []
  · rw [← hon]; iexact HrdM
  ihave %hau := isServerReqM_au true s E ({ ρ with wait := γw } : ReqNames) $$ HreqT
  ihave #HreqA : isServerReqM ({ ρ with wait := γw } : ReqNames).kv.au s E ({ ρ with wait := γw } : ReqNames) $$ []
  · rw [hau]; iexact HreqT
  ihave #HrdA : isServerReadM ({ ρ with wait := γw } : ReqNames).kv.au s E ρ.rd $$ []
  · rw [hau]; iexact HrdT
  ihave #Hlr' : etcdstart.srvLeaseRdN s E Γ.kv.lm $$ []
  · iexact Hlr
  -- the KV names' ties and R1, from the member's invariants and token registry
  ihave #⟨Hraft, Hkvi, -⟩ := isServerReadM_tie s E ρ.rd $$ HrdT
  ihave %hai := srvRaftLogInv_facts ρ.rd.raft $$ Hraft
  ihave #Hupd := tokRegistry_R1Upd ρ.rd.raft (Γ.au mid) Γ.cl hai hcl $$ Hreg
  imod kvInvOn_rlog ρ.rd.raft ρ.rd.kv ⊤ (fun _ _ => CoPset.mem_full) $$ Hkvi with %hrl
  imod kvInvOn_c0 ρ.rd.raft ρ.rd.kv ⊤ (fun _ _ => CoPset.mem_full) $$ Hkvi with %hc
  have hr : ({ ρ with wait := γw } : ReqNames).raft.raft.log = Γ.kv.rlog := hrl.symm.trans hk.2.2.2.2.2.2.1
  have Hany : E.authMode ≠ .any := by rw [HEa]; intro h; cases h
  ihave #Hpv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc $$ []
  · iPkgInit
  ihave #Psrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #HpinM : kvWlIsM ({ ρ with wait := γw } : ReqNames).kv.au ({ ρ with wait := γw } : ReqNames).kv none $$ []
  · rw [hau]; iunfold kvWlIsM; ipureintro; rfl
  iunfold etcdAddrAtW at Ha
  icases Ha with ⟨%σ, #Hga⟩
  ihave ⟨%P, %P', #Hap⟩ := grpcAddrAt_proto a (etcdSvcW (GF := GF) Γ none mid) $$ Hga
  subst Hlg'
  wp_apply (wp_ServeAt s a P P' E ({ ρ with wait := γw } : ReqNames) ρ.rd none cfg (fun _ _ _ => iprop(True)))
    $$ [Hz Hwb Hlg Hbemu Hgo Hpc] as %err -
  · iframe Hz Hwb Hlg Hbemu Hgo
    iframe #
    isplitr
    · ipureintro; exact ⟨Htos, Hwpi, Hms, Hbuq, Hany, Htb, Hmto⟩
    iintro %gs %lis %cid %mid' %R Hup
    imod Serve_dist.servesOnNC s a ({ ρ with wait := γw } : ReqNames) E cfg mid Γ γn gs lis cid mid' R hau HEa hk hh hr hc
        HL Hms wp_ttl $$ [Hpc Hup] with ⟨%c, %svcs, Hnew, Hlis, %Hnd, Hsv⟩
    · iframe Hpc Hup; iframe #
    imodintro
    isplitl [Hnew Hlis Hsv]
    · iexists etcdSvcW (GF := GF) Γ none mid
      iapply grpcServeTok_at
      iunfold grpcServeTokAt
      iexists c, svcs
      isplitl [Hnew]; · iexact Hnew
      isplitl [Hlis]; · iexact Hlis
      isplitr; · ipureintro; exact Hnd
      isplitr; · ileft; ipureintro; exact Hfit
      isplitr
      · iexists inferInstance, π, σ
        iexact Hga
      have hs : etcdSvcW (GF := GF) Γ none mid = etcdSvcOn Γ mid := by
        funext name; simp [etcdSvcW, hA]
      rw [hs]; iexact Hsv
    itrivial
  iapply HΦ
  ipureintro; trivial

/-- `Serve_dist.specOnNP_holds` at the linked TTL contract under the deployment's `leasePeersOk`. -/
theorem Serve_dist.specOnN_holds [HasExt reflectExt] [_root_.Perennial.net.Assumptions] (hlp : leasePeersOk) :
    Serve_dist.specOnN (GF := GF) (hG := hG) :=
  Serve_dist.specOnNP_holds (EtcdServer.wp_leaseTimeToLive hlp)

/-- **`etcdstart.Serve` on a member machine, proved** (#98 Serve_dist lead, 2026-12-19): `Serve_dist.specN` from its
two halves `specOnNP_holds` and `specOffNP_holds`, at the linked TTL contract `EtcdServer.wp_leaseTimeToLivePeer`
(`leaseTimeToLive.specPeer`, from the trust-boundary axiom `EtcdServer.leaseTimeToLive.implOk_peerProto`). A theorem
since 2026-12-19, under the deployment premise `leasePeersOk` until narrow R1 (2026-12-21), which replaced it by
`implOk_peerProto` (the member's peer URLs answer raft's peer protocol, which `isServerReqM` already carries); until
2026-12-19 the trust-boundary axiom of the same name (`Proof/.../etcd/dist/ServeDist.lean`, deleted; its docstring, in
git history, says why each entry of the table is true of Go), whose text lacked `leasePeersOk` (coordinator-E #92
7587499593: false of Go without it, a follower's `LeaseTimeToLive` forwarding to the leader's peer URLs,
`issues/etcd-leasehttp-timetolive-nil-response-panic.md`). -/
theorem Serve_dist.wp_proof [HasExt reflectExt] [_root_.Perennial.net.Assumptions] :
    Serve_dist.specN (GF := GF) (hG := hG) :=
  Serve_dist.wp_proof_of_on EtcdServer.wp_leaseTimeToLivePeer
    (Serve_dist.specOnNP_holds EtcdServer.wp_leaseTimeToLivePeer)

/-- `Serve_dist.spec` (the default slots, what the members' proofs take) from `Serve_dist.wp_proof`
(`spec_of_specN`). -/
theorem Serve_dist.wp_proof_lit [HasExt reflectExt] [_root_.Perennial.net.Assumptions] :
    Serve_dist.spec (GF := GF) (hG := hG) :=
  Serve_dist.spec_of_specN Serve_dist.wp_proof

end Perennial.EtcdGrove.etcd_dist
