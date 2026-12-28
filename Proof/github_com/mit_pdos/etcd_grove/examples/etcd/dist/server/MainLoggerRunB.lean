/- Lean-first (no Rocq counterpart).

**`MainLogger`'s run over an abstract built row** (skeleton batch 3, L8, etcd-grove-d4 hSC, 2026-12-11): the `NewServer`
step `MainLogger.nsStepB` is `MainLogger.nsStepC` (`MainLoggerRun.lean`) with the built member's row `memberBuiltLK K …`
replaced by a parameter `Bt` (I-F, I-R; `examples/etcd/dist/server/server.go` `MainLogger`, `NewServer` then
`s.Start()`, `etcdserver/server.go:531`): a crash-aware first start builds the member at its crash-aware row with the
inputs of the fresh keep's handover at `Start` (the facade's `MemberDiskI.built`, `crash/robust/NewServerFacade.lean`),
which the plain row has no slot for. `MainLogger.wp_proofRunB` is `MainLogger.wp_proofRunC` over `nsStepB`, its split and
`Start` (`memberBuiltLK_split`, `wp_Start_builtLK`) replaced by a start law `hStart` at `Bt` giving what they give.
`nsStepC K … = nsStepB (memberBuiltLK K …) …` definitionally (`nsStepC_eq_B`).
Defs tier (lemmas over specs taken as hypotheses).
-/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ExpiryCap
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.TokIssuer

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLoggerRun
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadyPublished
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerStocks

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace server

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- The lower bound belongs to the same committed request log at Start and Serve. -/
theorem kvInv_startLog [go_etcd_io.raft.v3.Assumptions] (γ : ServerRaftNames) (γk : KVNames) :
    ⊢ kvInv (GF := GF) γ γk ={⊤}=∗ ⌜γk.rlog = γ.raft.log⌝ := by
  iintro #Hinv
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  imod Hclose $$ [HL Hσ Hh HG] with -
  · inext; iexists L; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
  imodintro
  ipureintro
  exact Hok.2.2.2.2.2.2.1

end

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- The auth-on service shares the grant history and committed log with its apply worker.
The auth-off service needs only the ordinary KV agreement. -/
def kvServeCongr (au : Bool) (ρ : ReqNames) (Γ : DistView) : Prop :=
  bif au then kvCongr ρ.rd.kv Γ.kv ∧ ρ.rd.kv.hist = Γ.kv.hist ∧
    uint.Z ρ.rd.raft.ai0 = ρ.rd.raft.pre.length ∧ Γ.kv.rlog = ρ.rd.raft.raft.log ∧
    uint.Z ρ.rd.kv.c0 ≤ uint.Z ρ.rd.raft.ai0 ∧ Γ.cl = some ρ.rd.raft.raft.cl
  else kvCongr ρ.rd.kv Γ.kv

theorem kvServeCongr.basic {au : Bool} {ρ : ReqNames} {Γ : DistView} (h : kvServeCongr au ρ Γ) :
    kvCongr ρ.rd.kv Γ.kv := by
  cases au
  · exact h
  · exact h.1

theorem kvServeCongr.of_hist (au : Bool) (ρ : ReqNames) (Γ : DistView)
    (h : kvCongr ρ.rd.kv Γ.kv) (hh : ρ.rd.kv.hist = Γ.kv.hist)
    (hp : uint.Z ρ.rd.raft.ai0 = ρ.rd.raft.pre.length) (hl : Γ.kv.rlog = ρ.rd.raft.raft.log)
    (hc : uint.Z ρ.rd.kv.c0 ≤ uint.Z ρ.rd.raft.ai0) (hcl : Γ.cl = some ρ.rd.raft.raft.cl) :
    kvServeCongr au ρ Γ := by
  cases au
  · exact h
  · exact ⟨h, hh, hp, hl, hc, hcl⟩

/-- **The `NewServer` step over a built row `Bt`** (I-F, I-R; `server.go` `MainLogger`'s `NewServer(cfg)`): as
`MainLogger.nsStepC`, the success arm's `memberBuiltLK K srv ρ E₀ lg γn idm (2^48-1) false lm γl` replaced by
`Bt srv ρ E₀ γl` (the member's built row, at the server `srv`, its request names `ρ`, its apply environment `E₀` and
its lessor name `γl`). -/
def MainLogger.nsStepB (Bt : Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (Pl : GName → Prop)
    (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config)
    (lg : Loc) (pl : List github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Peer) (Γ : DistView) (au : Bool := false)
    (ReqOK : ReqNames → Prop := fun ρ => kvServeCongr au ρ Γ) : IProp GF :=
  iprop(∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cluster : Loc) (M : GMap GoString GoSlice)
      (pu cu : GoSlice) (fgp : Loc) (bch : Bool) (Φe : val → IProp GF),
    (⌜cfg = memberCfg cv lg cluster pu cu (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) ∧ fgp ≠ null ∧
        (∀ n, (M.lookup n).isSome ↔ n ∈ pl.map (·.Name')) ∧ 0 ≤ sint.Z cv.CorruptCheckTime'⌝ ∗
      cluster ↦$□ M ∗ ([∗map] n ↦ sl ∈ M, sl ↦*□ iuP pl n) ∗
      pu ↦*□ [httpURL cv.Peer'] ∗ cu ↦*□ [httpURL cv.Client'] ∗
      isFeatureGate (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) ∗
      featureIs (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) go!"CompactHashCheck" bch ∗
      featureIs (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) go!"LeaseCheckpoint" false ∗
      noProxyEnv (hG := hG) ∗ threadTok) -∗
    -- (#99 boot2, 2026-12-19) `restart := wal.Exist(cfg.WALDir())`, then `NewServer`
    (∀ rb : Bool, (∀ Φ : val → IProp GF,
      (∀ (srv : Loc) (err : GoInterface),
        ((⌜err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
          (⌜err = GoInterface.nil⌝ ∗ threadTok ∗
            ∃ (ρ : ReqNames) (E₀ : apply.AEnv GF) (γl : GName),
              ⌜ReqOK ρ ∧ Pl γl⌝ ∗
              -- (#99 boot2) the initial corruption check's checker, at a restart (a first start's `Exist` answers
              -- `false`: no initial check); (boot3) its resource given back into the built row
              ((⌜rb = false⌝ ∗ Bt srv ρ E₀ γl) ∨ srvInitCheckOk srv (Bt srv ρ E₀ γl)))) -∗
          Φ (PairV #srv #err)) -∗
      WP (App (Val (@! NewServer)) (Val #cfg)) {{ Φ }}) -∗ Φe #rb) -∗
    WP (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #cfg.DedicatedWALDir')) {{ Φe }})

/-- `nsStepC` is `nsStepB` at the plain row `memberBuiltLK K …` (definitional). -/
theorem MainLogger.nsStepC_eq_B (K : Bool) (Pl : GName → Prop)
    (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc)
    (pl : List github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Peer) (γn : NetNames GF) (idm : w64)
    (lm : lease.Mode) (Γ : DistView) (ReqOK : ReqNames → Prop := fun ρ => kvCongr ρ.rd.kv Γ.kv) :
    MainLogger.nsStepC K Pl cv lg pl γn idm lm Γ ReqOK =
      MainLogger.nsStepB (fun srv ρ E₀ γl => memberBuiltLK K srv ρ E₀ lg γn idm (2 ^ 48 - 1) false lm γl) Pl cv lg
        pl Γ false ReqOK := rfl

/-- **The start law at a built row `Bt`** (I-F, I-R; `etcdserver/server.go:531` `EtcdServer.Start`): from `Bt` and the
thread token, `s.Start()` gives the started member `memberUpLK K …` and what `memberBuiltLK_split` gives before `Start`
at the plain row (the ready channel's receiver share, the member's network entry and the peer handler's serving
resources: the HTTP server's `httpProcSlots` stock, named once by its owner, `srvServeSlots`, `NewServerStocks.lean`;
`notes/bounds-plan.md`). At the plain row it is `wp_Start_builtLK` after the split (`MainLogger.startB_builtLK`, the
facade). -/
abbrev MainLogger.startB (Bt : Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (K : Bool) (lg : Loc)
    (γn : NetNames GF) (idm : w64) (lm : lease.Mode) (wt : Bool) : Prop :=
  ∀ (srv : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (γl : GName),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ Bt srv ρ E₀ γl ∗ threadTok }}
      (App (Val (srv @!! go.GoType.PointerType EtcdServer.ty @!! go!"Start")) (Val #()))
    {{ RET #(); memberUpLK K srv ρ E₀ lg γn idm lm γl wt ∗ (srvReadyRecv srv ∗ srvReadyBoot srv ρ) ∗
        ∃ τ : SrvTr GF, srvNetMember γn srv idm τ ∗
          srvServeSlots γn τ }}

/-- **The start law at the plain row** (`memberBuiltLK_split`, then `wp_Start_builtLK` at the served row). -/
theorem MainLogger.startB_builtLK (wp_Start : EtcdServer.Start.spec (GF := GF) (hG := hG) (pool := true)) (K : Bool) (lg : Loc)
    (γn : NetNames GF) (idm : w64) (lm : lease.Mode) (Hrb48 : receiptBound GF ≤ 2 ^ 48) :
    MainLogger.startB (fun srv ρ E₀ γl => memberBuiltLK K srv ρ E₀ lg γn idm (2 ^ 48 - 1) false lm γl) K lg γn idm
      lm true := by
  have HrbN : receiptBound GF ≤ (2 ^ 48 - 1) + 1 := by have := Hrb48; omega
  intro srv ρ E₀ γl
  iintro %Φ ⟨#Psrv, Hmb, Htok⟩ HΦ
  icases memberBuiltLK_split K srv ρ E₀ lg γn idm (2 ^ 48 - 1) lm γl $$ Hmb with ⟨Hmb, #Hrr, %τ', #Hnm', Hsr⟩
  wp_apply (wp_Start_builtLK wp_Start K srv ρ E₀ lg γn idm (2 ^ 48 - 1) true HrbN lm γl Hrb48) $$ [Hmb Htok]
    as ⟨Hup, #Hrboot⟩
  · isplitl [Hmb]
    · iexact Hmb
    iexact Htok
  iapply HΦ
  isplitl [Hup]
  · iexact Hup
  isplitr
  · iframe Hrr Hrboot
  iexists τ'
  isplitr
  · iexact Hnm'
  unfold srvServeSlots
  iexact Hsr

/-- **The start law at an existential row** (a member built at some names `x`, as a caller's `NewServer` step that opens
the names inside an invariant gives it): from the start law at each `x`. -/
theorem MainLogger.startB_exists {α : Type} (Bt : α → Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (K : Bool)
    (lg : Loc) (γn : NetNames GF) (idm : w64) (lm : lease.Mode) {wt : Bool}
    (h : ∀ x, MainLogger.startB (GF := GF) (hG := hG) (Bt x) K lg γn idm lm wt) :
    MainLogger.startB (GF := GF) (hG := hG) (fun s ρ E₀ γl => iprop(∃ x, Bt x s ρ E₀ γl)) K lg γn idm lm wt := by
  intro srv ρ E₀ γl
  iintro %Φ ⟨#Psrv, ⟨%x, Hb⟩, Htok⟩ HΦ
  iapply (h x srv ρ E₀ γl) $$ [Hb Htok] HΦ
  iframe Psrv
  isplitl [Hb]
  · iexact Hb
  iexact Htok

/-- A restarted lessor can start at the recovered snapshot. Only the
lease-free Serve proof still uses the original reader contract. -/
def memberLeaseAt (s : Loc) (E : apply.AEnv GF) (m : lease.Mode) : IProp GF :=
  if m = .none then srvLeaseRd s E m else iprop(∃ σ₀ : lease.LSnap, lease.srvInvAt s E m σ₀)

instance memberLeaseAt_persistent (s : Loc) (E : apply.AEnv GF) (m : lease.Mode) :
    Persistent (memberLeaseAt s E m) := by
  unfold memberLeaseAt
  split <;> infer_instance

omit package_sem in
/-- The peers' round tripper of the member's lease part (2026-12-28): what a follower's `leaseTimeToLive` forwards
through. -/
theorem memberLeaseAt_peerRt (s : Loc) (E : apply.AEnv GF) (m : lease.Mode) :
    memberLeaseAt s E m ⊢ srvPeerRt s := by
  unfold memberLeaseAt
  split
  · exact srvLeaseRd_peerRt s E m
  · iintro ⟨%σ₀, #H⟩
    iapply lease.srvInvAt_peerRt s E m σ₀ $$ H

omit package_sem in
theorem memberLeaseAt_lessorRd (s : Loc) (E : apply.AEnv GF) (m : lease.Mode) :
    memberLeaseAt s E m ⊢
      srvLessorRd s (mvcc.api.mvccLeases E.γ) ∗ lease.lessorRdPool (mvcc.api.mvccLeases E.γ) := by
  unfold memberLeaseAt
  split
  · exact srvLeaseRd_lessorRd s E m
  iintro ⟨%σ₀, #H⟩
  iapply lease.srvInvAt_lessorRd s E m σ₀ $$ H

theorem memberLeaseAt_of_snapshot (s : Loc) (E : apply.AEnv GF) (m : lease.Mode) (σ₀ : lease.LSnap) :
    lease.srvInvAt s E m σ₀ ⊢ memberLeaseAt s E m := by
  iintro Hinv
  iunfold memberLeaseAt
  by_cases h : m = .none
  · rw [if_pos h]
    iunfold srvLeaseRd
    iexists true
    iright
    isplitr
    · ipureintro; exact h
    iexists σ₀; iexact Hinv
  rw [if_neg h]
  iexists σ₀; iexact Hinv

/-- The revocable service reads this generation's journal at the
same lessor used by the apply worker. -/
def memberTag (E : apply.AEnv GF) (r : ReadNames) : IProp GF :=
  iprop(⌜E.lpRow ≠ none ∧ r.raft.pre = []⌝ ∗
    leaseTags.monitor (mvcc.api.mvccLeases E.γ) r)

instance memberTag_persistent (E : apply.AEnv GF) (r : ReadNames) :
    Persistent (memberTag (GF := GF) E r) := by unfold memberTag; infer_instance

def memberLeaseReady (s : Loc) (E : apply.AEnv GF) (r : ReadNames) (m : lease.Mode) : IProp GF :=
  if m = .revocable then iprop(memberLeaseAt s E m ∗ memberTag E r) else memberLeaseAt s E m

instance memberLeaseReady_persistent (s : Loc) (E : apply.AEnv GF) (r : ReadNames) (m : lease.Mode) :
    Persistent (memberLeaseReady s E r m) := by unfold memberLeaseReady; split <;> infer_instance

omit package_sem in
theorem memberLeaseReady_reader (s : Loc) (E : apply.AEnv GF) (r : ReadNames) (m : lease.Mode) :
    memberLeaseReady s E r m ⊢ memberLeaseAt s E m := by
  unfold memberLeaseReady; split
  · iintro ⟨H,-⟩; iexact H
  · iintro H; iexact H

/-- The auth service may look up only tokens issued by this generation's
provider. Its registry refers to the same log used by the apply worker. -/
def memberRegistry (E : apply.AEnv GF) (r : ServerRaftNames) : IProp GF :=
  iprop(□ ∀ γa : auth.AuthNames, ⌜E.authMode = .on γa⌝ -∗ tokRegistry r γa.tok)

instance memberRegistry_persistent (E : apply.AEnv GF) (r : ServerRaftNames) :
    Persistent (memberRegistry (GF := GF) E r) := by unfold memberRegistry; infer_instance

theorem memberRegistry_intro (E : apply.AEnv GF) (r : ServerRaftNames) (γa : auth.AuthNames)
    (h : E.authMode = .on γa) :
    tokRegistry (GF := GF) r γa.tok ⊢ memberRegistry E r := by
  iintro #H
  iunfold memberRegistry
  iintro !> %γa' %h'
  have he : γa = γa' := by injection (h.symm.trans h')
  subst γa'; iexact H

/-- Whether a boot needs its `Start` to give the publication: a member that serves leases, or that keeps a KV floor
of the name `g` (#102 item 9). With auth on it is always given. -/
abbrev needPub (lm : lease.Mode) (g : Option GName) : Bool := g.isSome || decide (lm ≠ .none)

/-- A started member keeps its own auth store through peer startup and the
wait for readiness. The store belongs to this incarnation, and issues the internal
root tokens of its own reads (`srvRootAuthAt`, #102 item 9). With auth on, and with auth off at `pub`
(`needPub`), a ready member has its publication (`Ready`); without `pub` and with auth off the
resource reduces to `memberUpLK` definitionally.
`wt` is `lent.isNone` of the member's start (`memberUpLK`'s; no default). -/
def memberUpAt (au : Bool) (K : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (m : lease.Mode) (γl : GName) (ready : Bool := true) (high : List EntryModel := [])
    (Ready : apply.AEnv GF → IProp GF := fun E => readyPublished E ρ high)
    (df : Option (Loc → apply.AEnv GF → IProp GF) := none) (pub : Bool := decide (m ≠ .none)) (wt : Bool) : IProp GF :=
  iprop(∃ (E : apply.AEnv GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γw : GName),
    ⌜envAgree E E₀ ∧ ρ.kv.au = au ∧ (∃ γa, E.authMode = .on γa) ∧ cfg.Logger' = lg ∧
      (cfg.TracerOptions' = slice.nil ∧ cfg.EnableDistributedTracing' = false) ∧
      cfg.WatchProgressNotifyInterval' = 0 ∧ mvcc.api.mvccLeases E.γ = γl ∧ cfg.MaxTxnOps' = W64 128⌝ ∗
    srvRunPool s E ρ.rd ∗ srvVerPool s E ∗ srvRevokeBuilt s E ∗ clusterVersionOk s ∗
    isServerReqM ρ.kv.au s E { ρ with wait := γw } ∗ isServerReadM ρ.kv.au s E ρ.rd ∗
    (bif au then iprop(srvAuthLb s E ∗ srvAuthStoreOn s E.authMode E.RD ∗ memberRegistry E ρ.rd.raft ∗
      srvRootAuthAt s E.authMode ∗ (bif ready then Ready E else srvReadyRecvAt s (readyPublished E ρ high))) else
      bif pub then iprop(srvAuthLb s E ∗ (bif ready then Ready E else srvReadyRecvAt s (readyPublished E ρ high)))
      else srvAuthLb s E) ∗
    srvGoRes s ∗ srvLgReader s ∗
    memberReadSlots s ρ.rd ∗
    srvWatchBuilt s E ∗ srvServeFacts s E cfg ∗
    srvBemuReader s ∗
    srvPeerCtl γn s id ∗ memberLeaseReady s E ρ.rd m ∗
    -- (restart walk G5, ledger 2026-12-11) at `K = true` the stop right at some escrow `Img`: a crash-mode `Start`
    -- escrows the stop's leftovers (`stopCleanupImage.specCrash`), not the stopped member's image
    (∃ (dd : GoString) (w : GName),
      bif K then iprop(∃ Img : IProp GF, srvStopRightG s E ρ dd Img (srvStopReqK (wt && K) s E ρ dd w))
      else srvStopRight s E ρ.rd.raft.raft ρ id dd (srvStopReqK (wt && K) s E ρ dd w)) ∗
    (match df with
      | none => iprop(srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false)
      | some D => iprop(D s E ∗ srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false)))

/-- (#102 item 6, 2026-12-22) **What a member started at a lent `NewServer` stops with** (`wt = false`: the crash
boot's; `memberUp_splitStop`'s shape), at one apply environment `E`: the request and read sides, the run pools, the
revocation's built part (from which `Stop` borrows the transport's reader slot), the `GoAttach` resources, the logger's
reader slot, and the stop right at exactly the request `srvStopReq`. The rest of the row is dropped.

To call `HardStop` or `Stop` the caller also needs that request, none of whose parts is here: the boot evidence
`srvBootApplied ρ`, auth off (`srvStop.scope`: at `au = true` the right is unusable), the data directory `srvDataDir s dd`
and the serving readers `srvStopReaders E`, which this member's row holds only inside the persistent `srvRunPool`. The
escrow `Img` is unnamed (`memberUpAt`'s): the caller learns nothing of what the stop left; a crash finds raft's records in
`rnDurInvK`. -/
theorem memberUpAt_stopRight (au : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (lm : lease.Mode) (γl : GName) (ready : Bool) (high : List EntryModel) (Ready : apply.AEnv GF → IProp GF)
    (df : Option (Loc → apply.AEnv GF → IProp GF)) (pub : Bool) :
    memberUpAt (GF := GF) au true s ρ E₀ lg γn id lm γl ready high Ready df pub (wt := false) ⊢
      ∃ (E : apply.AEnv GF) (γw : GName) (dd : GoString) (Img : IProp GF), ⌜envAgree E E₀ ∧ ρ.kv.au = au⌝ ∗
        isServerReqM ρ.kv.au s E { ρ with wait := γw } ∗ isServerReadM ρ.kv.au s E ρ.rd ∗
        srvRunPool s E ρ.rd ∗ srvVerPool s E ∗ srvRevokeBuilt s E ∗ srvGoRes s ∗ srvLgReader s ∗
        srvStopRightG s E ρ dd Img (srvStopReq s E ρ dd) := by
  iintro H
  iunfold memberUpAt at H
  icases H with ⟨%E, %cfg, %γw, %HE, #Hpool, #Hvp, #Hrs, -, #Hreq, #Hrd, -, Hgo, Hlg, -, -, -, -, -, -,
    ⟨%dd, %w, Hright⟩, -⟩
  simp only [Bool.and_true, srvStopReqK, Bool.cond_false, Bool.cond_true]
  icases Hright with ⟨%Img, Hright⟩
  iexists E, γw, dd, Img
  isplitr
  · ipureintro; exact ⟨HE.1, HE.2.1⟩
  iframe Hreq Hrd Hpool Hvp Hrs Hgo Hlg Hright

theorem memberUpAt_req (au : Bool) (K : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (lm : lease.Mode) (γl : GName) (high : List EntryModel)
    (df : Option (Loc → apply.AEnv GF → IProp GF) := none)
    (pub : Bool := decide (lm ≠ .none)) (wt : Bool) :
    memberUpAt (GF := GF) au K s ρ E₀ lg γn id lm γl false high (df := df) (pub := pub) (wt := wt) ⊢
      (srvLgReader s -∗ memberUpAt au K s ρ E₀ lg γn id lm γl false high (df := df) (pub := pub) (wt := wt)) ∗ srvLgReader s ∗
      ∃ (on : Bool) (E : apply.AEnv GF) (ρ' : ReqNames), isServerReqM on s E ρ' ∗ srvPeerServeOk s E ρ' := by
  iintro H
  iunfold memberUpAt at H
  icases H with ⟨%E, %cfg, %γw, %HE, #Hpool, #Hvp, #Hrs, #Hcvo, #Hreq, #Hrd, Hlb, Hgo, Hlg, Hrr, Hwb, Hsf, Hbemu, Hpc, #Hlrd,
    Hright, Hcca⟩
  ihave #Hlr := memberLeaseReady_reader s E ρ.rd lm $$ Hlrd
  ihave #Hl := memberLeaseAt_lessorRd s E lm $$ Hlr
  icases Hl with ⟨#Hl1, #Hl2⟩
  isplitl [Hlb Hgo Hrr Hwb Hsf Hbemu Hpc Hright Hcca]
  · iintro Hlg
    iunfold memberUpAt
    iexists E, cfg, γw
    isplitr
    · ipureintro; exact HE
    iframe Hpool Hvp Hrs Hcvo Hreq Hrd Hlb Hgo Hlg Hrr Hwb Hsf Hbemu Hpc Hlrd Hright Hcca
  isplitl [Hlg]
  · iexact Hlg
  iexists ρ.kv.au, E, { ρ with wait := γw }
  isplitr
  · iexact Hreq
  iapply srvPeerServeOk_intro ρ.kv.au s E { ρ with wait := γw }
  isplitr
  · iexact Hreq
  isplitr
  · iexact Hrd
  isplitr
  · iexact Hl1
  isplitr
  · iexact Hl2
  isplitr
  · iexact Hpool
  isplitr
  · iexact Hvp
  iexact Hcvo

/-- `memberUpAt_req` with the request names' read names those of the row (`ρ'` is `ρ` up to its wait registry; #99 boot8). -/
theorem memberUpAt_reqRd (au : Bool) (K : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (lm : lease.Mode) (γl : GName) (high : List EntryModel)
    (df : Option (Loc → apply.AEnv GF → IProp GF) := none)
    (pub : Bool := decide (lm ≠ .none)) (wt : Bool) :
    memberUpAt (GF := GF) au K s ρ E₀ lg γn id lm γl false high (df := df) (pub := pub) (wt := wt) ⊢
      (srvLgReader s -∗ memberUpAt au K s ρ E₀ lg γn id lm γl false high (df := df) (pub := pub) (wt := wt)) ∗ srvLgReader s ∗
      ∃ (on : Bool) (E : apply.AEnv GF) (ρ' : ReqNames), ⌜ρ'.rd = ρ.rd⌝ ∗ isServerReqM on s E ρ' ∗ srvPeerServeOk s E ρ' := by
  iintro H
  iunfold memberUpAt at H
  icases H with ⟨%E, %cfg, %γw, %HE, #Hpool, #Hvp, #Hrs, #Hcvo, #Hreq, #Hrd, Hlb, Hgo, Hlg, Hrr, Hwb, Hsf, Hbemu, Hpc, #Hlrd,
    Hright, Hcca⟩
  ihave #Hlr := memberLeaseReady_reader s E ρ.rd lm $$ Hlrd
  ihave #Hl := memberLeaseAt_lessorRd s E lm $$ Hlr
  icases Hl with ⟨#Hl1, #Hl2⟩
  isplitl [Hlb Hgo Hrr Hwb Hsf Hbemu Hpc Hright Hcca]
  · iintro Hlg
    iunfold memberUpAt
    iexists E, cfg, γw
    isplitr
    · ipureintro; exact HE
    iframe Hpool Hvp Hrs Hcvo Hreq Hrd Hlb Hgo Hlg Hrr Hwb Hsf Hbemu Hpc Hlrd Hright Hcca
  isplitl [Hlg]
  · iexact Hlg
  iexists ρ.kv.au, E, { ρ with wait := γw }
  isplitr
  · ipureintro; rfl
  isplitr
  · iexact Hreq
  iapply srvPeerServeOk_intro ρ.kv.au s E { ρ with wait := γw }
  isplitr
  · iexact Hreq
  isplitr
  · iexact Hrd
  isplitr
  · iexact Hl1
  isplitr
  · iexact Hl2
  isplitr
  · iexact Hpool
  isplitr
  · iexact Hvp
  iexact Hcvo

/-- A receive on the readiness channel gives the publication from the
same server whose request and read handles will be handed to Serve, and (#102 item 6, 2026-12-22) that this
server applied the cluster's bootstrap log, which a stop request needs. -/
theorem readyForServe
    (au K : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (lm : lease.Mode) (γl : GName) (high : List EntryModel)
    (df : Option (Loc → apply.AEnv GF → IProp GF) := none)
    (pub : Bool := decide (lm ≠ .none)) (wt : Bool) :
    {{ memberUpAt au K s ρ E₀ lg γn id lm γl false high (df := df) (pub := pub) (wt := wt) ∗ srvReadyBoot s ρ }}
      (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"ReadyNotify")) (Val #()))
    {{ (rdc : GoChan), RET #rdc; ∃ (γ : ChanNames) (P : IProp GF),
        ownBroadcastChan rdc γ P .Unknown ∗ (P ={⊤}=∗ memberUpAt au K s ρ E₀ lg γn id lm γl true high (df := df) (pub := pub) (wt := wt) ∗
          srvBootApplied ρ) }} := by
  iintro %Φ ⟨Hup, #Hr⟩ HΦ
  by_cases hold : au = false ∧ pub = false
  · obtain ⟨rfl, rfl⟩ := hold
    wp_apply (EtcdServer.ReadyNotify.wp_proofBoot s ρ) $$ [] as %rdc ⟨%γ, %P, #Hc, #HP⟩
    · iexact Hr
    iapply HΦ
    iexists γ, P
    iframe Hc
    iintro Hp
    imod HP $$ Hp with #Hboot
    imodintro
    iframe Hboot
    simp only [memberUpAt, Bool.cond_false, Bool.cond_true]
    iexact Hup
  iunfold memberUpAt at Hup
  icases Hup with ⟨%E, %cfg, %γw, %HE, #Hpool, #Hvp, #Hrs, #Hcvo, #Hreq, #Hrd, Hauth, Hgo, Hlg, Hrr, Hwb, Hsf, Hbemu, Hpc, #Hlrd,
    Hright, Hcca⟩
  simp only [Bool.cond_false]
  ihave ⟨#Hready, Hnext⟩ : iprop(srvReadyRecvAt s (readyPublished E ρ high) ∗ (readyPublished E ρ high -∗
      (bif au then iprop(srvAuthLb s E ∗ srvAuthStoreOn s E.authMode E.RD ∗ memberRegistry E ρ.rd.raft ∗
        srvRootAuthAt s E.authMode ∗ readyPublished E ρ high)
       else bif pub then iprop(srvAuthLb s E ∗ readyPublished E ρ high) else srvAuthLb s E))) $$ [Hauth]
  · cases au
    · have hp : pub = true := by
        cases pub
        · exact (hold ⟨rfl, rfl⟩).elim
        · rfl
      simp only [Bool.cond_false, hp, Bool.cond_true]
      icases Hauth with ⟨#Hlb, #Hready⟩
      isplitr
      · iexact Hready
      iintro Hpub; iframe Hlb Hpub
    · simp only [Bool.cond_true]
      icases Hauth with ⟨#Hlb, #Hstore, #Hreg, #Hroot, #Hready⟩
      isplitr
      · iexact Hready
      iintro Hpub; iframe Hlb Hstore Hreg Hroot Hpub
  wp_apply (EtcdServer.ReadyNotify.wp_proofAt s (readyPublished E ρ high)) $$ [] as %rdc ⟨%γ, #Hc⟩
  · iexact Hready
  iapply HΦ
  iexists γ, iprop(|={⊤}=> readyPublished E ρ high)
  iframe Hc
  iintro Hpub; imod Hpub with #Hpub; imodintro
  ihave #Hboot := readyPublished_boot E ρ high $$ Hpub
  ihave Hauth := Hnext $$ Hpub
  iframe Hboot
  iunfold memberUpAt
  iexists E, cfg, γw
  isplitr
  · ipureintro; exact HE
  simp only [Bool.cond_true]
  iframe Hpool Hvp Hrs Hcvo Hreq Hrd Hauth Hgo Hlg Hrr Hwb Hsf Hbemu Hpc Hlrd Hright Hcca

abbrev MainLogger.startBAt (au : Bool) (Bt : Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (K : Bool) (lg : Loc)
    (γn : NetNames GF) (idm : w64) (lm : lease.Mode) (high : List EntryModel := [])
    (df : Option (Loc → apply.AEnv GF → IProp GF) := none) (pub : Bool := decide (lm ≠ .none)) (wt : Bool) : Prop :=
  ∀ (srv : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (γl : GName),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ Bt srv ρ E₀ γl ∗ threadTok }}
      (App (Val (srv @!! go.GoType.PointerType EtcdServer.ty @!! go!"Start")) (Val #()))
    {{ RET #(); memberUpAt au K srv ρ E₀ lg γn idm lm γl false high (df := df) (pub := pub) (wt := wt) ∗ (srvReadyRecv srv ∗ srvReadyBoot srv ρ) ∗
        ∃ τ : SrvTr GF, srvNetMember γn srv idm τ ∗
          srvServeSlots γn τ }}

abbrev MainLogger.serveAt [π : NetProtoGS] (au : Bool) (K : Bool) (γl : GName) (lg : Loc) (m : Member) (idm : w64)
    (lm : lease.Mode) (Γ : DistView) (high : List EntryModel) (R : apply.AEnv GF → IProp GF)
    (df : Option (Loc → apply.AEnv GF → IProp GF) := none) (pub : Bool := decide (lm ≠ .none))
    (Addr : IProp GF := etcdAddrAt (Gg := hG.goose_globalGS) m.client Γ idm)
    (ReqOK : ReqNames → Prop := fun ρ => kvServeCongr au ρ Γ) (wt : Bool) : Prop :=
  ∀ (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (γn : NetNames GF), ReqOK ρ →
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
        zapLoggerOk lg ∗ memberUpAt au K s ρ E₀ lg γn idm lm γl true high (df := df) (pub := pub) (wt := wt) ∗ R E₀ ∗
        -- (FIT (A) step 2, #81) the cluster's KV workload pinned at no restriction
        kvWlIs Γ.kv none ∗
        Addr }}
      (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Serve)) (Val #s))
        (Val #m.client))
    {{ (err : GoInterface), RET #err; True }}

/-- A start without authentication needs no information about earlier publications. -/
theorem MainLogger.startBAt_of_off (Bt : Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (K : Bool)
    (lg : Loc) (γn : NetNames GF) (idm : w64) {wt : Bool}
    (h : MainLogger.startB (GF := GF) (hG := hG) Bt K lg γn idm .none wt) (high : List EntryModel) :
    MainLogger.startBAt (GF := GF) (hG := hG) false
      (fun s ρ E γl => iprop(Bt s ρ E γl ∗ monoListLbOwn ρ.kv.rlog high ∗ authExpiryCap false ρ.kv)) K lg γn idm .none high (wt := wt) := by
  intro srv ρ E₀ γl
  iintro %Φ ⟨#Hpkg, ⟨Hb, -⟩, Htok⟩ HΦ
  have h' : MainLogger.startBAt (GF := GF) (hG := hG) false Bt K lg γn idm .none high (wt := wt) := h
  iapply (h' srv ρ E₀ γl) $$ [Hb Htok] HΦ
  iframe Hpkg Hb Htok

theorem MainLogger.startBAt_exists (au : Bool) {α : Type} (Bt : α → Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (K : Bool)
    (lg : Loc) (γn : NetNames GF) (idm : w64) (lm : lease.Mode) (high : List EntryModel)
    (df : Option (Loc → apply.AEnv GF → IProp GF) := none) (pub : Bool := decide (lm ≠ .none)) {wt : Bool}
    (h : ∀ x, MainLogger.startBAt (GF := GF) (hG := hG) au (Bt x) K lg γn idm lm high df pub wt) :
    MainLogger.startBAt (GF := GF) (hG := hG) au (fun s ρ E₀ γl => iprop(∃ x, Bt x s ρ E₀ γl)) K lg γn idm lm high df pub wt := by
  intro srv ρ E₀ γl
  iintro %Φ ⟨#Psrv, ⟨%x, Hb⟩, Htok⟩ HΦ
  iapply (h x srv ρ E₀ γl) $$ [Hb Htok] HΦ
  iframe Psrv
  isplitl [Hb]
  · iexact Hb
  iexact Htok

set_option maxHeartbeats 6400000 in
/-- **`MainLogger`'s run over a built row `Bt`** (`MainLogger.wp_proofRunC` over `nsStepB`; its split and `Start` replaced by
the start law `hStart` at `Bt`). -/
theorem MainLogger.wp_proofRunB {au wt : Bool}
    (wp_proxyEnvSet : proxyEnvSet.spec (GF := GF) (hG := hG))
    (wp_inCluster : inCluster.spec (GF := GF) (hG := hG))
    (wp_serverConfig : serverConfig.spec (GF := GF) (hG := hG))
    (wp_WALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (wp_CorruptionChecker : EtcdServer.CorruptionChecker.spec (GF := GF) (hG := hG))
    (wp_ListenProto : net.Listen.specProto (GF := GF) (hG := hG))
    (wp_NewPeerHandler_dist : NewPeerHandler_dist.spec (GF := GF) (hG := hG))
    (wp_PeerServe_dist : PeerServe_dist.specG (GF := GF) (hG := hG))
    (wp_holdForever : holdForever.spec (GF := GF) (hG := hG))
    (wp_HandleHealth : etcdhttp.HandleHealth.spec (GF := GF) (hG := hG))
    [π : NetProtoGS] [ThreadBoundLe GF (2 ^ 28)] (HLv : srvLevels (GF := GF))
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") (K : Bool) (Bt : Loc → ReqNames → apply.AEnv GF → GName → IProp GF)
    (Pl : GName → Prop) (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc)
    (d : Deployment) (i : Nat) (m : Member) (γ : SrvRaft) (γn : NetNames GF) (idm : w64) (lm : lease.Mode)
    (Γ : DistView) (high : List EntryModel) (R : IProp GF) (R' : apply.AEnv GF → IProp GF) (HγnN : γn.N = srvNet γ) (Hγndir : γn.dir = dirD d)
    (Hwf : d.WellFormed) (Hm : d.members[i]? = some m) (Hdir : go!"http://" ++ m.peer ∈ dirD d idm)
    (df : Option (Loc → apply.AEnv GF → IProp GF) := none) (pub : Bool := decide (lm ≠ .none))
    (Addr : IProp GF := etcdAddrAt (Gg := hG.goose_globalGS) m.client Γ idm)
    (ReqOK : ReqNames → Prop := fun ρ => kvServeCongr au ρ Γ)
    (hStart : MainLogger.startBAt (GF := GF) (hG := hG) au Bt K lg γn idm lm high df pub wt)
    (hServe : ∀ γl, Pl γl → MainLogger.serveAt (GF := GF) (hG := hG) au K γl lg m idm lm Γ high R' df pub Addr ReqOK wt)
    -- (#102 item 9) before it is ready, the started member serves its health endpoints if it has an address for them,
    -- and the start's `R` becomes what the `Serve` step takes
    (hHealth : ∀ (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (γl : GName), ReqOK ρ → Pl γl →
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ memberUpAt au K s ρ E₀ lg γn idm lm γl false high (df := df) (pub := pub) (wt := wt) ∗ R ⊢ |NC={⊤}=>
        memberUpAt au K s ρ E₀ lg γn idm lm γl false high (df := df) (pub := pub) (wt := wt) ∗ R' E₀ ∗
          □ (⌜m.health ≠ []⌝ → etcdhttp.healthServeAt s m.health))
    -- (#99, helper "http", 2026-12-19) the peer hashKV route's answer contract `Hk` (default: none), its content
    -- implying the network's `hkv` claim (default: `γn` is `memberNet …`, which claims nothing), and its source at
    -- every started member (default: `hkvAnsSrc_trivial`)
    (Hk : HkvAns GF := fun _ _ => iprop(True))
    (HγnHk : ∀ (R : http.HReq) (w : List w8), hkvBodyOk Hk R w ⊢ γn.hkv R w := by hkv_tie_trivial)
    (hSrc : ∀ (s : Loc) (E : apply.AEnv GF) (ρ ρ0 : ReqNames), ReqOK ρ0 → ρ.rd = ρ0.rd →
      srvPeerServeOk s E ρ ⊢ hkvAnsSrc E.γ Hk := by hkv_src_trivial) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
        zapLoggerOk lg ∗ threadTok ∗ configRepr cv d i ∗
        http.httpProtoAtG (Gg := hG.goose_globalGS) m.peer (raftProto (netRh γn)) ∗
        Addr ∗
        kvWlIs Γ.kv none ∗
        -- the program's start is over (2026-12-24)
        startOver ∗ R ∗
        MainLogger.nsStepB Bt Pl cv lg (d.members.map peerOf) Γ au ReqOK }}
      (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLogger)) (Val #cv))
        (Val #lg))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hzlg, Htok, #Hcfg, #Hown, Hat, #Hpin, #Hover, HR, HNS⟩
  iunfold configRepr at Hcfg
  icases Hcfg with ⟨%m', %Hm', #Hcl⟩
  obtain ⟨Hm'', Hcv⟩ := Hm'
  obtain rfl : m = m' := Option.some.inj (Hm.symm.trans Hm'')
  generalize hcl : cv.Cluster' = cl at Hcv
  subst Hcv
  obtain ⟨-, Hnnd, -, -, -⟩ := Hwf.members
  ihave #Pes : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart $$ []
  · iPkgInit
  ihave #Pesrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  (try wp_auto)
  -- `proxyEnvSet()`: return if set
  ihave #Ptl : isPkgInit (PROP := IProp GF) pkg_id.internal.testlog $$ []
  · iPkgInit
  wp_apply wp_proxyEnvSet $$ [$Ptl] as %bp Hnp
  cases bp
  rotate_left
  · (try wp_auto)
    iapply HΦ; itrivial
  try simp only [Bool.false_eq_true, ↓reduceIte]
  icases Hnp with #Hnp0
  ihave #Hnp := noProxyEnv_intro $$ [$Hnp0 $Hover]
  (try wp_auto)
  -- `!inCluster(c)`: return
  wp_apply (wp_inCluster _ (d.members.map peerOf)) $$ [] as %bc -
  · iExactEq Hcl; rfl
  cases bc
  · simp only [Bool.not_false]
    (try wp_auto)
    iapply HΦ; itrivial
  simp only [Bool.not_true]
  (try wp_auto)
  -- `serverConfig(c, lg)`
  wp_apply (wp_serverConfig _ (d.members.map peerOf) lg (by rw [peerOf_names]; exact Hnnd)) $$ []
    as %cfg ⟨%cluster, %M, %pu, %cu, %fgp, %Hsc, #Hclm, #Hsls, #Hpu, #Hcu, #Hfg, #Hfic, #Hfgc, #Hflc, -⟩
  · isplitr
    · iExactEq Hcl; rfl
    iexact Hzlg
  (try wp_auto)
  -- (#99 boot2) `restart := wal.Exist(cfg.WALDir())`: `WALDir()` the dedicated WAL directory
  ihave #Hpcfg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  have Hwne : cfg.DedicatedWALDir' ≠ [] := by
    rw [Hsc.1]; simp [memberCfg]
  ipersist cfg
  ihave #Hcfgf := cfg
  iStructNamed Hcfgf
  wp_apply (wp_WALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) $$ [] as -
  · iframe #
  -- the `NewServer` step: `wal.Exist`, then `NewServer`
  iunfold MainLogger.nsStepB at HNS
  wp_apply HNS $$ [Htok] as %rb HNSW
  · isplitr
    · ipureintro; exact ⟨Hsc.1, Hsc.2.1, Hsc.2.2, by simpa [configOf] using Hwf.checkPeriods.1⟩
    iframe
    iframe #
    isplitr
    · iExactEq Hpu; rfl
    iExactEq Hcu; rfl
  (try wp_auto)
  wp_apply HNSW as %srv %err Hres
  icases Hres with (⟨%Herr, Htok⟩ | ⟨%Herr, Htok, %ρ, %E₀, %γl, %Hγn, Hic⟩)
  · -- `NewServer` failed: return
    cases err with
    | nil => exact absurd rfl Herr
    | ok ei => ?_
    (try wp_auto)
    iapply HΦ; itrivial
  subst Herr
  -- (#99 boot2) `if restart && c.InitialCorruptCheck { if err := s.CorruptionChecker().InitialCheck(); err != nil
  -- { panic } }`
  icases Hic with (⟨%Hrb, Hmb⟩ | Hic)
  focus
    subst Hrb
    (try wp_auto)
  rotate_left
  focus
    iunfold srvInitCheckOk at Hic
    icases Hic with ⟨%cc, %Ric, #Hccf, #Hict, HRic, HQic⟩
    cases rb
    focus
      iapply fupd_wp
      imod HQic $$ HRic with Hmb
      imodintro
      (try wp_auto)
    rotate_left
    focus
      rcases hic : d.cfg.initialCorruptCheck with _ | _
      focus
        iapply fupd_wp
        imod HQic $$ HRic with Hmb
        imodintro
        try simp only [configOf, hic]
        (try wp_auto)
      rotate_left
      focus
        try simp only [configOf, hic]
        (try wp_auto)
        -- the check runs: `s.CorruptionChecker().InitialCheck()` returns `nil`
        wp_apply (wp_CorruptionChecker srv (GoInterface.ok cc)) $$ []
        · iframe #
        (try wp_auto)
        -- (#99 boot7) the check lends the main thread's level 0 (held here: before `Start`, `NewServer` gave
        -- the thread token back), the storage lock's reader slot
        icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨H0, Htf⟩
        wp_apply Hict $$ [H0 HRic] as %e ⟨%He, H0, HRic⟩
        · iframe H0 HRic
        ihave Htok := (threadTok_level0 (GF := GF)).2 $$ [H0 Htf]
        · iframe H0 Htf
        iapply fupd_wp
        imod HQic $$ HRic with Hmb
        imodintro
        subst He
        (try wp_auto)
  all_goals (
  obtain ⟨Hcg, HPl⟩ := Hγn
  -- `s.Start()`: the start law `hStart` (at the built row `Bt`), which also gives what `memberBuiltLK_split` gives
  -- before `Start` at the plain row: the ready channel's receiver share, the peer handler's server's resources
  (try wp_auto)
  wp_apply (hStart srv ρ E₀ γl) $$ [Hmb Htok] as ⟨Hup, ⟨-, #Hrboot⟩, %τ', #Hnm', Hsr⟩
  · isplitl [Hmb]
    · iexact Hmb
    iexact Htok
  iunfold srvServeSlots at Hsr
  (try wp_auto)
  -- `net.Listen("tcp", c.Peer)`: at the member's own peer address
  ihave #HnetPk : isPkgInit (PROP := IProp GF) pkg_id.net $$ []
  · solve_pkg_init
  wp_apply (wp_Listen_httpProtoAtG wp_ListenProto go!"tcp" m.peer (raftProto (netRh γn))) $$ [] as %pl %lerr Hl
  · (try iframe HnetPk)
    isplitr
    · ipureintro; rfl
    iexact Hown
  icases Hl with (⟨%Hle, Hlo⟩ | %Hle)
  rotate_left
  · cases lerr with
    | nil => exact absurd rfl Hle
    | ok ei => ?_
    (try wp_auto)
    iapply HΦ; itrivial
  subst Hle
  (try wp_auto)
  -- `go http.Serve(pl, etcdhttp.NewPeerHandler(lg, s))`
  icases memberUpAt_reqRd au K srv ρ E₀ lg γn idm lm γl high df pub wt $$ Hup with ⟨Hup, Hlg, %onr, %Er, %ρr, %Hρr, #Hreq, #Hpso⟩
  -- (#85 h39) the thread bound `2 ^ 29` from the dist line's `2 ^ 28` (`ThreadBoundLe.pow_succ`), `srvLevels`, and the
  -- directory's distinct hosts (`dirD_ok`)
  ihave #Hsrc := hSrc srv Er ρr ρ Hcg Hρr $$ Hpso
  wp_apply (wp_NewPeerHandler_dist HLv lg srv γn idm τ' onr Er ρr m.peer (by rw [Hγndir]; exact (dirD_ok Hwf).2.1)
      (by rw [Hγndir]; exact Hdir) Hmux Hk HγnHk) $$ [Hlg] as %h ⟨Hh, Hlg⟩
  · isplitr
    · iexact Hzlg
    isplitr
    · iexact Hnm'
    isplitr
    · iexact Hreq
    isplitr
    · iexact Hpso
    isplitl [Hlg]
    · iexact Hlg
    iexact Hsrc
  ihave Hup := Hup $$ Hlg
  (try wp_auto)
  wp_apply wp_fork $$ [Hsr Hlo Hh]
  · (try wp_auto)
    wp_apply (wp_PeerServe_dist pl h m.peer γn τ') $$ [Hsr Hlo Hh] as %perr -
    · isplitr
      · iexact Hown
      isplitl [Hlo]
      · iexact Hlo
      isplitl [Hh]
      · iexact Hh
      iExactEq Hsr; rfl
    ipureintro; exact isPanic_intoVal perr
  (try wp_auto)
  -- the health endpoints, at an address of their own if the member has one
  ipersist c
  ihave #Hcfl := c
  iStructNamed Hcfl
  ipersist lg
  ipersist s
  iapply wp_ncfupd _ _ rfl
  iapply ncfupd_wand
  isplitl [Hup HR]
  · iapply (hHealth srv ρ E₀ γl Hcg HPl)
    iframe Hup HR
    solve_pkg_init
  iintro ⟨Hup, HR, #Hhv⟩
  wp_join (Q := fun v => iprop(⌜v = executeVal ∨ v = returnVal #()⌝)) at (if: _ then _ else _) as %hvh
  · by_cases hh : m.health = []
    · simp only [hh, _root_.decide_true, Bool.not_true]
      wp_auto
      ipureintro; exact Or.inl rfl
    simp only [hh, _root_.decide_false, Bool.not_false]
    wp_auto
    ihave #Hsv := Hhv $$ []
    · ipureintro; exact hh
    ihave #Hsv' := Hsv
    iunfold etcdhttp.healthServeAt at Hsv'
    icases Hsv' with ⟨%Ph, %Eh', %ρh', %γrh, %ch, %Frh, -, #Hah, -⟩
    wp_apply (wp_Listen_httpProtoAtG wp_ListenProto go!"tcp" m.health Ph) $$ [] as %hl %hlerr Hl
    · (try iframe HnetPk)
      isplitr
      · ipureintro; rfl
      iexact Hah
    icases Hl with (⟨%Hle, Hlo⟩ | %Hle)
    rotate_left
    · cases hlerr with
      | nil => exact absurd rfl Hle
      | ok ei => ?_
      wp_auto
      ipureintro; exact Or.inr rfl
    subst Hle
    wp_auto
    have hNSM := http.NewServeMux_ok (GF := GF)
    unfold http.NewServeMux_spec at hNSM
    wp_apply hNSM $$ [] as %mux Hmx
    wp_apply (etcdhttp.wp_HandleHealth_at wp_HandleHealth HLv Hmux lg mux srv m.health) $$ [Hmx] as Hmx
    · iframe Hmx; iframe #
    (try wp_auto)
    wp_apply wp_fork $$ [Hlo Hmx]
    · (try wp_auto)
      wp_apply (etcdhttp.wp_ServeHealth_at hl mux m.health) $$ [Hlo Hmx] as %herr -
      · iframe Hlo Hmx
      ipureintro; exact isPanic_intoVal herr
    (try wp_auto)
    ipureintro; exact Or.inl rfl
  rcases hvh with rfl | rfl
  rotate_left
  · wp_auto
    iapply HΦ; itrivial
  (try wp_auto)
  -- `<-s.ReadyNotify()`
  wp_apply (readyForServe au K srv ρ E₀ lg γn idm lm γl high df pub wt) $$ [Hup] as %rdc ⟨%γrd, %P, #Hbc, Hready⟩
  · iframe Hup Hrboot
  ihave #Hich := ownBroadcastChan_is_chan _ _ _ _ $$ Hbc
  wp_apply_core chan.wp_receive (V := Unit) rdc γrd $$ Hich
  iintro ⟨-, -, -, -⟩
  iapply broadcast_chan_receive _ _ _ _ _ $$ Hbc
  iintro ⟨Hpub, -⟩
  iapply fupd_wp
  imod Hready $$ Hpub with ⟨Hup, -⟩
  imodintro
  (try wp_auto)
  -- `etcdstart.Serve(s, c.Client)`: the `Serve` step
  wp_apply (hServe γl HPl srv ρ E₀ γn Hcg) $$ [Hup HR Hat] as %serr -
  · isplitr
    · iexact Hzlg
    isplitl [Hup]
    · iexact Hup
    iframe HR
    isplitr
    · iexact Hpin
    iexact Hat
  cases serr with
  | ok ei =>
    (try wp_auto)
    iapply HΦ; itrivial
  | nil =>
  (try wp_auto)
  -- `holdForever()`: it does not return
  wp_apply wp_holdForever as HF
  iexfalso
  iexact HF)



end proof

end server
end etcd_dist
end EtcdGrove
end Perennial

end
