/- Lean-first (no Rocq counterpart).

**`MainLogger`'s run over an abstract built row** (skeleton batch 3, L8, etcd-grove-d4 hSC, 2026-12-11): the `NewServer`
step `MainLogger.nsStepB` is `MainLogger.nsStepC` (`MainLoggerRun.lean`) with the built member's row `memberBuiltLK K …`
replaced by a parameter `Bt` (I-F, I-R; `examples/etcd/dist/server/server.go` `MainLogger`, `NewServer` then
`s.Start()`, `etcdserver/server.go:531`): a crash-aware first start builds the member at its crash-aware row with the
inputs of the fresh keep's handover at `Start` (the facade's `MemberDiskI.built`, `crash/robust/NewServerFacade.lean`),
which the plain row has no slot for. The start law `MainLogger.startB`/`startBAt` at `Bt` gives what the split and
`Start` (`memberBuiltLK_split`, `wp_Start_builtLK`) give at the plain row. The run over them is `MainLogger.wp_proofRunB`
(`MainLoggerRunAt.lean`).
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
thread token, `s.Start()` gives the started member `memberUpL` and what `memberBuiltLK_split` gives before `Start`
at the plain row (the ready channel's receiver share, the member's network entry and the peer handler's serving
resources: the HTTP server's `httpProcSlots` stock, named once by its owner, `srvServeSlots`, `NewServerStocks.lean`;
`notes/bounds-plan.md`). At the plain row it is `wp_Start_builtLK` after the split (`MainLogger.startB_builtLK`, the
facade). -/
abbrev MainLogger.startB (Bt : Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (lg : Loc)
    (γn : NetNames GF) (idm : w64) (lm : lease.Mode) : Prop :=
  ∀ (srv : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (γl : GName),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ Bt srv ρ E₀ γl ∗ threadTok }}
      (App (Val (srv @!! go.GoType.PointerType EtcdServer.ty @!! go!"Start")) (Val #()))
    {{ RET #(); memberUpL srv ρ E₀ lg γn idm lm γl ∗ (srvReadyRecv srv ∗ srvReadyBoot srv ρ) ∗
        ∃ τ : SrvTr GF, srvNetMember γn srv idm τ ∗
          srvServeSlots γn τ }}

/-- **The start law at the plain row** (`memberBuiltLK_split`, then `wp_Start_builtLK` at the served row). -/
theorem MainLogger.startB_builtLK (wp_Start : EtcdServer.Start.spec (GF := GF) (hG := hG) (pool := true)) (K : Bool) (lg : Loc)
    (γn : NetNames GF) (idm : w64) (lm : lease.Mode) (Hrb48 : receiptBound GF ≤ 2 ^ 48) :
    MainLogger.startB (fun srv ρ E₀ γl => memberBuiltLK K srv ρ E₀ lg γn idm (2 ^ 48 - 1) false lm γl) lg γn idm
      lm := by
  have HrbN : receiptBound GF ≤ (2 ^ 48 - 1) + 1 := by have := Hrb48; omega
  intro srv ρ E₀ γl
  iintro %Φ ⟨#Psrv, Hmb, Htok⟩ HΦ
  icases memberBuiltLK_split K srv ρ E₀ lg γn idm (2 ^ 48 - 1) lm γl $$ Hmb with ⟨Hmb, #Hrr, %τ', #Hnm', Hsr⟩
  wp_apply (wp_Start_builtLK wp_Start K srv ρ E₀ lg γn idm (2 ^ 48 - 1) true HrbN lm γl Hrb48) $$ [Hmb Htok]
    as ⟨Hup, #Hrboot⟩
  · isplitl [Hmb]
    · iexact Hmb
    isplitr
    · iintro %h; cases h
    iexact Htok
  simp only [Bool.cond_false]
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
theorem MainLogger.startB_exists {α : Type} (Bt : α → Loc → ReqNames → apply.AEnv GF → GName → IProp GF)
    (lg : Loc) (γn : NetNames GF) (idm : w64) (lm : lease.Mode)
    (h : ∀ x, MainLogger.startB (GF := GF) (hG := hG) (Bt x) lg γn idm lm) :
    MainLogger.startB (GF := GF) (hG := hG) (fun s ρ E₀ γl => iprop(∃ x, Bt x s ρ E₀ γl)) lg γn idm lm := by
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

/-- **A member's stop right at `stop`** (#102 item 6): a start whose program will stop its member (`stop = true`: at a
first start with `Config.StopAfter`) has it, with the record of the server's data directory (`srvDataDir`) that a stop
request needs; (2026-12-27) any other gave it up, for the pools its requests borrow from (`EtcdServer.Start.spec`'s `nv`). -/
abbrev memberStopRow (K : Bool) (s : Loc) (ρ : ReqNames) (E : apply.AEnv GF) (id : w64)
    (SR : GoString → GName → IProp GF) (stop : Bool) : IProp GF :=
  bif stop then iprop(∃ (γg : GoNames) (dd : GoString) (w : GName), srvDataDir s dd ∗
      bif K then iprop(∃ Img : IProp GF, srvStopRightG s γg E ρ dd Img (SR dd w))
      else srvStopRight s γg E ρ.rd.raft.raft ρ id dd (SR dd w))
  else iprop(True)

omit [HasExt netExt] package_sem client_sem in
/-- A lent start's stop right, as `EtcdServer.Start.spec` gives it with the pools (`nv := !stop`), is the member's. -/
theorem memberStopRow_of (s : Loc) (ρ : ReqNames) (E : apply.AEnv GF) (id : w64) (SR : GoString → GName → IProp GF)
    (stop : Bool) (dd' : GoString) (w : GName) (Img : GoString → IProp GF) :
    srvDataDir s dd' ∗ (if (true && !stop) = true then iprop(True) else iprop(∃ (γg : GoNames) (dd : GoString),
        (if True then iprop(True) else srvServeKit s E γg) ∗ srvStopRightG s γg E ρ dd (Img dd) (SR dd w))) ⊢ memberStopRow (GF := GF) true s ρ E id SR stop := by
  cases stop
  · simp only [memberStopRow, Bool.cond_false]
    iintro -; itrivial
  simp only [memberStopRow, Bool.cond_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨#Hd, %γg, %dd, -, H⟩
  icases srvStopRightG_dd s γg E ρ dd dd' _ _ $$ [H] with ⟨%hdd, H⟩
  · iframe H Hd
  subst hdd
  iexists γg, dd, w
  iframe Hd
  iexists Img dd
  iexact H

/-- A started member keeps its own auth store through peer startup and the
wait for readiness. The store belongs to this incarnation, and issues the internal
root tokens of its own reads (`srvRootAuthAt`, #102 item 9). With auth on, and with auth off at `pub`
(`needPub`), a ready member has its publication (`Ready`); without `pub` and with auth off the
resource is `memberUpL`'s.
`wt` is `lent.isNone` of the member's start (no default), whose stop request carries the WAL's stop claim. `stop`: the
member's program will stop it, so that it has its stop right (`memberStopRow`) and its requests attach (`srvReqPools`);
at `false` it never stops, and serves. -/
def memberUpAt (au : Bool) (K : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (m : lease.Mode) (γl : GName) (ready : Bool := true) (high : List EntryModel := [])
    (Ready : apply.AEnv GF → IProp GF := fun E => readyPublished E ρ high)
    (df : Option (Loc → apply.AEnv GF → IProp GF) := none) (pub : Bool := decide (m ≠ .none)) (wt : Bool)
    (stop : Bool := false) : IProp GF :=
  iprop(∃ (E : apply.AEnv GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γw : GName),
    ⌜envAgree E E₀ ∧ ρ.kv.au = au ∧ (∃ γa, E.authMode = .on γa) ∧ cfg.Logger' = lg ∧
      (cfg.TracerOptions' = slice.nil ∧ cfg.EnableDistributedTracing' = false ∧ cfg.EnableGRPCGateway' = false) ∧
      cfg.WatchProgressNotifyInterval' = 0 ∧ mvcc.api.mvccLeases E.γ = γl ∧ cfg.MaxTxnOps' = W64 128⌝ ∗
    srvReqPools s E ρ.rd (!stop) ∗ srvRevokeBuilt s E ∗ clusterVersionOk s ∗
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
    memberStopRow K s ρ E id (fun dd w => srvStopReqK (wt && K) s E ρ dd w) stop ∗
    (match df with
      | none => iprop(srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false)
      | some D => iprop(D s E ∗ srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false)))

theorem memberUpAt_req (au : Bool) (K : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (lm : lease.Mode) (γl : GName) (high : List EntryModel)
    (df : Option (Loc → apply.AEnv GF → IProp GF) := none)
    (pub : Bool := decide (lm ≠ .none)) (wt : Bool) {stop : Bool} :
    memberUpAt (GF := GF) au K s ρ E₀ lg γn id lm γl false high (df := df) (pub := pub) (wt := wt) (stop := stop) ⊢
      (srvLgReader s -∗ memberUpAt au K s ρ E₀ lg γn id lm γl false high (df := df) (pub := pub) (wt := wt) (stop := stop)) ∗ srvLgReader s ∗
      ∃ (on : Bool) (E : apply.AEnv GF) (ρ' : ReqNames), isServerReqM on s E ρ' ∗ srvPeerServeOk s E ρ' := by
  iintro H
  iunfold memberUpAt at H
  icases H with ⟨%E, %cfg, %γw, %HE, #Hpool, #Hrs, #Hcvo, #Hreq, #Hrd, Hlb, Hgo, Hlg, Hrr, Hwb, Hsf, Hbemu, Hpc, #Hlrd,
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
    iframe Hpool Hrs Hcvo Hreq Hrd Hlb Hgo Hlg Hrr Hwb Hsf Hbemu Hpc Hlrd Hright Hcca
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
  iexact Hcvo

/-- `memberUpAt_req` with the request names' read names those of the row (`ρ'` is `ρ` up to its wait registry; #99 boot8). -/
theorem memberUpAt_reqRd (au : Bool) (K : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (lm : lease.Mode) (γl : GName) (high : List EntryModel)
    (df : Option (Loc → apply.AEnv GF → IProp GF) := none)
    (pub : Bool := decide (lm ≠ .none)) (wt : Bool) {stop : Bool} :
    memberUpAt (GF := GF) au K s ρ E₀ lg γn id lm γl false high (df := df) (pub := pub) (wt := wt) (stop := stop) ⊢
      (srvLgReader s -∗ memberUpAt au K s ρ E₀ lg γn id lm γl false high (df := df) (pub := pub) (wt := wt) (stop := stop)) ∗ srvLgReader s ∗
      ∃ (on : Bool) (E : apply.AEnv GF) (ρ' : ReqNames), ⌜ρ'.rd = ρ.rd⌝ ∗ isServerReqM on s E ρ' ∗ srvPeerServeOk s E ρ' := by
  iintro H
  iunfold memberUpAt at H
  icases H with ⟨%E, %cfg, %γw, %HE, #Hpool, #Hrs, #Hcvo, #Hreq, #Hrd, Hlb, Hgo, Hlg, Hrr, Hwb, Hsf, Hbemu, Hpc, #Hlrd,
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
    iframe Hpool Hrs Hcvo Hreq Hrd Hlb Hgo Hlg Hrr Hwb Hsf Hbemu Hpc Hlrd Hright Hcca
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
  iexact Hcvo

/-- A receive on the readiness channel gives the publication from the
same server whose request and read handles will be handed to Serve, and (#102 item 6, 2026-12-22) that this
server applied the cluster's bootstrap log, which a stop request needs. -/
theorem readyForServe
    (au K : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (lm : lease.Mode) (γl : GName) (high : List EntryModel)
    (df : Option (Loc → apply.AEnv GF → IProp GF) := none)
    (pub : Bool := decide (lm ≠ .none)) (wt : Bool) {stop : Bool} :
    {{ memberUpAt au K s ρ E₀ lg γn id lm γl false high (df := df) (pub := pub) (wt := wt) (stop := stop) ∗ srvReadyBoot s ρ }}
      (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"ReadyNotify")) (Val #()))
    {{ (rdc : GoChan), RET #rdc; ∃ (γ : ChanNames) (P : IProp GF),
        ownBroadcastChan rdc γ P .Unknown ∗ (P ={⊤}=∗ memberUpAt au K s ρ E₀ lg γn id lm γl true high (df := df) (pub := pub) (wt := wt) (stop := stop) ∗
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
  icases Hup with ⟨%E, %cfg, %γw, %HE, #Hpool, #Hrs, #Hcvo, #Hreq, #Hrd, Hauth, Hgo, Hlg, Hrr, Hwb, Hsf, Hbemu, Hpc, #Hlrd,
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
  iframe Hpool Hrs Hcvo Hreq Hrd Hauth Hgo Hlg Hrr Hwb Hsf Hbemu Hpc Hlrd Hright Hcca

abbrev MainLogger.startBAt (au : Bool) (Bt : Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (K : Bool) (lg : Loc)
    (γn : NetNames GF) (idm : w64) (lm : lease.Mode) (high : List EntryModel := [])
    (df : Option (Loc → apply.AEnv GF → IProp GF) := none) (pub : Bool := decide (lm ≠ .none)) (wt : Bool)
    (stop : Bool := false) : Prop :=
  ∀ (srv : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (γl : GName),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ Bt srv ρ E₀ γl ∗ threadTok }}
      (App (Val (srv @!! go.GoType.PointerType EtcdServer.ty @!! go!"Start")) (Val #()))
    {{ RET #(); memberUpAt au K srv ρ E₀ lg γn idm lm γl false high (df := df) (pub := pub) (wt := wt) (stop := stop) ∗ (srvReadyRecv srv ∗ srvReadyBoot srv ρ) ∗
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

/-- A plain member is the crash-aware one that never stops, with auth off and no lease mode. -/
theorem memberUpAt_of_L (K : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (γl : GName) (ready wt : Bool) :
    memberUpL (GF := GF) s ρ E₀ lg γn id .none γl ⊢ memberUpAt false K s ρ E₀ lg γn id .none γl ready (wt := wt) := by
  iintro H
  iunfold memberUpL at H
  icases H with ⟨%E, %cfg, %γw, %HE, #Hrp, #Hvp, #Hrs, #Hcvo, #Hreq, #Hrd, Hlb, Hgo, Hlg, Hrr, Hwb, Hsf, Hbemu, Hpc, #Hlrd,
    Hcca⟩
  iunfold memberUpAt
  iexists E, cfg, γw
  isplitr
  · ipureintro; exact HE
  ihave #Hpools := (srvReqPools_never s E ρ.rd).2 $$ []
  · iframe Hrp Hvp
  obtain ⟨-, hau, -⟩ := HE
  rw [hau]
  simp only [memberLeaseReady, memberLeaseAt, memberStopRow, reduceCtorEq, ↓reduceIte, Bool.cond_false, Bool.not_false,
    ne_eq, not_true_eq_false, decide_false]
  iframe Hpools Hrs Hcvo Hreq Hrd Hlb Hgo Hlg Hrr Hwb Hsf Hbemu Hpc Hlrd Hcca

omit [Fs.FsSemOk] [ExtSemantics Fs.fsExt] [HasExt Fs.fsExt] package_sem in
/-- The other way: a ready crash-aware member that never stops, with auth off and no lease mode, is a plain one. -/
theorem memberUpL_of_At (K : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (γl : GName) (ready wt : Bool) (high : List EntryModel) (Ready : apply.AEnv GF → IProp GF) :
    memberUpAt false K s ρ E₀ lg γn id .none γl ready high Ready (wt := wt) ⊢ memberUpL (GF := GF) s ρ E₀ lg γn id .none γl := by
  iintro H
  iunfold memberUpAt at H
  icases H with ⟨%E, %cfg, %γw, %HE, #Hpools, #Hrs, #Hcvo, #Hreq, #Hrd, Hlb, Hgo, Hlg, Hrr, Hwb, Hsf, Hbemu, Hpc, #Hlrd, -,
    Hcca⟩
  ihave ⟨#Hrp, #Hvp⟩ := (srvReqPools_never s E ρ.rd).1 $$ []
  · iExactEq Hpools; rfl
  iunfold memberUpL
  iexists E, cfg, γw
  isplitr
  · ipureintro; exact HE
  simp only [memberLeaseReady, memberLeaseAt, reduceCtorEq, ↓reduceIte, Bool.cond_false,
    ne_eq, not_true_eq_false, decide_false]
  iframe Hrp Hvp Hrs Hcvo Hreq Hrd Hlb Hgo Hlg Hrr Hwb Hsf Hbemu Hpc Hlrd Hcca

theorem MainLogger.startBAt_of_startB (Bt : Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (K : Bool)
    (lg : Loc) (γn : NetNames GF) (idm : w64) {wt : Bool}
    (h : MainLogger.startB (GF := GF) (hG := hG) Bt lg γn idm .none) :
    MainLogger.startBAt (GF := GF) (hG := hG) false Bt K lg γn idm .none (wt := wt) := by
  intro srv ρ E₀ γl
  iintro %Φ ⟨#Psrv, Hb, Htok⟩ HΦ
  wp_apply (h srv ρ E₀ γl) $$ [Hb Htok] as ⟨Hup, Hr, Hs⟩
  · iframe Hb Htok
  iapply HΦ
  iframe Hr Hs
  iapply (memberUpAt_of_L K srv ρ E₀ lg γn idm γl false wt) $$ Hup

/-- With authentication off and no lease mode, a member's row does not read its earlier publications. -/
theorem memberUpAt_off_high (K : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (γl : GName) (ready : Bool) (high : List EntryModel) (wt stop : Bool) :
    memberUpAt (GF := GF) false K s ρ E₀ lg γn id .none γl ready high (wt := wt) (stop := stop) =
      memberUpAt false K s ρ E₀ lg γn id .none γl ready [] (wt := wt) (stop := stop) := by
  unfold memberUpAt
  simp only [Bool.cond_false, ne_eq, not_true_eq_false, decide_false]

/-- A start without authentication needs no information about earlier publications. -/
theorem MainLogger.startBAt_of_off (Bt : Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (K : Bool)
    (lg : Loc) (γn : NetNames GF) (idm : w64) {wt stop : Bool}
    (h : MainLogger.startBAt (GF := GF) (hG := hG) false Bt K lg γn idm .none (wt := wt) (stop := stop))
    (high : List EntryModel) :
    MainLogger.startBAt (GF := GF) (hG := hG) false
      (fun s ρ E γl => iprop(Bt s ρ E γl ∗ monoListLbOwn ρ.kv.rlog high ∗ authExpiryCap false ρ.kv)) K lg γn idm .none high (wt := wt) (stop := stop) := by
  intro srv ρ E₀ γl
  iintro %Φ ⟨#Hpkg, ⟨Hb, -⟩, Htok⟩ HΦ
  have h' : MainLogger.startBAt (GF := GF) (hG := hG) false Bt K lg γn idm .none high (wt := wt) (stop := stop) := by
    intro srv ρ E₀ γl
    rw [memberUpAt_off_high]
    exact h srv ρ E₀ γl
  iapply (h' srv ρ E₀ γl) $$ [Hb Htok] HΦ
  iframe Hpkg Hb Htok

theorem MainLogger.startBAt_exists (au : Bool) {α : Type} (Bt : α → Loc → ReqNames → apply.AEnv GF → GName → IProp GF) (K : Bool)
    (lg : Loc) (γn : NetNames GF) (idm : w64) (lm : lease.Mode) (high : List EntryModel)
    (df : Option (Loc → apply.AEnv GF → IProp GF) := none) (pub : Bool := decide (lm ≠ .none)) {wt : Bool} {stop : Bool}
    (h : ∀ x, MainLogger.startBAt (GF := GF) (hG := hG) au (Bt x) K lg γn idm lm high df pub wt stop) :
    MainLogger.startBAt (GF := GF) (hG := hG) au (fun s ρ E₀ γl => iprop(∃ x, Bt x s ρ E₀ γl)) K lg γn idm lm high df pub wt stop := by
  intro srv ρ E₀ γl
  iintro %Φ ⟨#Psrv, ⟨%x, Hb⟩, Htok⟩ HΦ
  iapply (h x srv ρ E₀ γl) $$ [Hb Htok] HΦ
  iframe Psrv
  isplitl [Hb]
  · iexact Hb
  iexact Htok

end proof

end server
end etcd_dist
end EtcdGrove
end Perennial

end
