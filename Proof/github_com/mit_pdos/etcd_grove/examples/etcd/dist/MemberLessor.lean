/-
**A started member whose lessor is at a given name** (F2's P-L1, PROPOSED with `Serve_dist_proposed.spec`
(`AuthServeProposed.lean`, the merged F2/F7 proposal), 2026-11-26; the auth-lease review's F2, `/shared/tmp/coord-03/rev-f7c-report.md`). Lean-first (no Rocq
counterpart). Definitions only (and `memberUpOnL_eq`, by `rfl`). Also here, moved from `AuthServeProposed.lean` so that the Spec files can
import them (F7 step 3's preparation): `authNamesFreshD` (a member's fresh auth authorities, with auth on) and
`etcdstart.memberUpOnL` (`memberUpOn` with the lessor at `γl`).

`etcdstart.memberUpL s ρ E₀ lg γn id m γl` is `etcdstart.memberUp s ρ E₀ lg γn id m` with its server's
environment's lessor name `mvcc.api.mvccLeases E.γ` equal to `γl`: the name the lessor was made at
(`lease.NewLessor.specAt`, through `NewServer.specG_dist_proposed`'s `mvccLeases E.γ = γl`). Through
`Serve_dist`'s exclusive resources (the member's start), it ties the view's `Γ.ls mid` to the serving member's
real lessor; `etcdAddr_set` mints address facts for any `Γ`, so `Serve_dist`'s premise is the only place that can.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthApplyRes
public import Proof.go_etcd_io.etcd.server.v3.auth.Boot
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorSlot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.PeerServeOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **`γa`'s fresh authorities, which P-A1 moves from `NewServer` to the start** (one per name of
`auth.AuthNames`, each at the value the server's boot allocates today). Today they are allocated inside
`NewServer` (its post's `∃ γa`): the history and its companions by `auth.authBoot_alloc` /
`auth.authHist_alloc` (`auth/Boot.lean`, `auth/Model.lean`), inside `NewAuthStore`'s boot proof
(`auth.newAuthStore_boot`, `auth_store_boot_on` in `etcdserver/Results.lean`); the token names by the
simple provider (`newTokenProviderSimple.lean`: `γf` an empty map, `γt` by `auth.tokAlloc γf`); the
readiness cell `γy` by `srvTpInv_alloc` (`InvStart.lean`). With P-A1 the start allocates them per member
(as `clusterAllocN` does the KV names) and hands them over:
* `hist`: the history's whole authority at the boot state `[bootState]` (`authHist_alloc` at
  `hs := [bootState]`; split into `authHist`'s three quarters and `authHistRev`'s quarter, `authHist_full`);
* `cur`: the latest state's ghost variable, whole, at `bootState` (`authHist_alloc` splits it in halves);
* `tok`: the issued tokens' authority, none issued (`auth.tokAuth γa.tok γa.fresh ∅`, `tokAlloc`);
* `fresh`: the issue rights' authority, none minted (`authFreshInit (.on γa)`);
* `pub`: the published index's authority at `0` (`auth.authPubAuth γa 0`);
* `fen`, `fca`: the `enabled` field's and the permission cache's ghost variables, at `false` and
  `(null, 0)`;
* `cap`: the cap's authority at `[bootState, bump bootState]` (`auth.capAuth`; its lower bound
  `capLb` follows from it);
* `bk`: the current backend's ghost variable, unset (any value), whole;
* `succ`: the succession token;
* `rdt`: the readers' tickets' authority, none out (`ownTokAuth γa.rdt 0`);
* `rdy`: the readiness cell's mono-nat authority at `0`, whole (`srvTpInv_alloc`'s; `NewServer` keeps a
  half and puts the other in the readiness invariant, which names the server's location).
Not here: the simple provider's token keeper map (`γk`, a ghost map of `Loc`s, not an `AuthNames`
field: the provider's own, allocated in `NewServer` as now) and the backend's names (`d.γB`, the
member's backend, allocated by `NewServer`'s backend construction). -/
def authNamesFreshD (γa : auth.AuthNames) : IProp GF :=
  iprop(monoListAuthOwn γa.hist 1 [auth.bootState] ∗
    ghostVar γa.cur 1 auth.bootState ∗
    auth.tokAuth γa.tok γa.fresh ∅ ∗
    authFreshInit (.on γa) ∗
    auth.authPubAuth γa 0 ∗
    ghostVar γa.fen 1 false ∗
    ghostVar γa.fca 1 ((null : Loc), 0) ∗
    auth.capAuth γa [auth.bootState, auth.bump auth.bootState] ∗
    (∃ γ0 : GName × GName × GName, ghostVar γa.bk 1 γ0) ∗
    token γa.succ ∗
    ownTokAuth γa.rdt 0 ∗
    monoNatAuthOwn γa.rdy 1 0)

end defs

namespace etcdstart

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- Reader slots retained by the serving member, in all auth and keep modes. -/
abbrev memberReadSlots (s : Loc) (γr : ReadNames) : IProp GF :=
  iprop([∗list] _x ∈ List.replicate memberReadN (), srvReadReader s γr)

/-- **`memberUp` with the lessor at `γl`** (PROPOSED, see the file header): `memberUp`'s body, and
`mvcc.api.mvccLeases E.γ = γl` for its environment `E`; but in place of the raw stocks `memberUp` keeps (`srvServeStock s E ∗
srvRunReadStock s ρ.rd`), the gRPC run pool built from them and the revocation's built part (`srvRunPool s E ρ.rd ∗
srvRevokeBuilt s E`, both persistent: `srvRunPool_init`, in the `Start` wrappers after `Start` returns; #85 S3,
coordinator-E 7429684748, 2026-12-05). The dist line's peer routes, which Go starts after `s.Start()` beside the client
server, borrow from that same pool, so it exists once the member is up, not only inside `Serve_dist`. (#85 h36,
2026-12-05) And the server's `clusterVersionOk s` (with its cluster's `Version()` contract), kept from the built server
(`isServerBuiltC_cv`) for the peer `/version` route (`srvPeerServeOk`'s `etcdhttp.verSrvOk`). -/
def memberUpL (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (m : lease.Mode) (γl : GName)
    -- (etcd-grove#94 pinH interp-reach, 2026-12-16) the member's place in the network, `srvPeerCtl` by default; `Serve_dist`
    -- takes only its process fact (`Serve_dist.specN`)
    (PC : IProp GF := srvPeerCtl γn s id)
    -- (etcd-grove#94 interp-reach servedist, 2026-12-19) the member's lease part at its environment, `srvLeaseRd` by
    -- default; `Serve_dist` takes it without the peers' round tripper (`srvLeaseRdN`). A function of the server, the
    -- environment and the mode, so that its default depends on no earlier argument (a dependent `optParam` blocks `simp`
    -- from rewriting the mode `m`)
    (LR : Loc → apply.AEnv GF → lease.Mode → IProp GF := fun s E m => srvLeaseRd s E m) : IProp GF :=
  iprop(∃ (E : apply.AEnv GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γw : GName),
    ⌜envAgree E E₀ ∧ ρ.kv.au = false ∧ (∃ γa, E.authMode = .on γa) ∧ cfg.Logger' = lg ∧
      (cfg.TracerOptions' = slice.nil ∧ cfg.EnableDistributedTracing' = false ∧ cfg.EnableGRPCGateway' = false) ∧
      cfg.WatchProgressNotifyInterval' = 0 ∧ mvcc.api.mvccLeases E.γ = γl ∧ cfg.MaxTxnOps' = W64 128⌝ ∗
    srvRunPool s E ρ.rd ∗ srvVerPool s E ∗ srvRevokeBuilt s E ∗ clusterVersionOk s ∗
    isServerReqM ρ.kv.au s E { ρ with wait := γw } ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ srvAuthLb s E ∗
    srvGoRes s ∗ srvLgReader s ∗
    memberReadSlots s ρ.rd ∗
    srvWatchBuilt s E ∗ srvServeFacts s E cfg ∗
    srvBemuReader s ∗
    PC ∗ LR s E m ∗
    (∃ dd : GoString, srvStopRight s E ρ.rd.raft.raft ρ id dd) ∗
    -- (#84 part 2, B, 2026-12-05) the TLS fallback off: the configuration's `ClientCertAuthEnabled` false
    srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false)

/-- **`memberUpL` at a run's keep mode `K`** (P4-8; moved here P4-9, `Serve_dist.specCanon`'s auth-off row): the stop
right at `Start`'s request `srvStopReqK (wt && K) … w` (some `w`). At `K = false` it is `memberUpL` (`memberUpLK_false`); at
`K = true` it is not (the stop right's channel carries `srvStopReq ∗ token w`). (#102 item 6, 2026-12-22) `wt` is
`lent.isNone` of the member's start, with no default, so that every user says which start it has: `true` at a start that
is not lent, whose request at `K = true` carries the WAL's stop claim (there the claim is in the crash custody, so nobody
can send the request and the right is unusable); `false` at a lent start, whose crash side keeps raft's records
(`RNEnv.keep`) and whose request is exactly `srvStopReq s E ρ dd`. At `K = false` it has no effect. -/
def memberUpLK (K : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (m : lease.Mode) (γl : GName) (wt : Bool) : IProp GF :=
  iprop(∃ (E : apply.AEnv GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γw : GName),
    ⌜envAgree E E₀ ∧ ρ.kv.au = false ∧ (∃ γa, E.authMode = .on γa) ∧ cfg.Logger' = lg ∧
      (cfg.TracerOptions' = slice.nil ∧ cfg.EnableDistributedTracing' = false ∧ cfg.EnableGRPCGateway' = false) ∧
      cfg.WatchProgressNotifyInterval' = 0 ∧ mvcc.api.mvccLeases E.γ = γl ∧ cfg.MaxTxnOps' = W64 128⌝ ∗
    srvRunPool s E ρ.rd ∗ srvVerPool s E ∗ srvRevokeBuilt s E ∗ clusterVersionOk s ∗
    isServerReqM ρ.kv.au s E { ρ with wait := γw } ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ srvAuthLb s E ∗
    srvGoRes s ∗ srvLgReader s ∗
    memberReadSlots s ρ.rd ∗
    srvWatchBuilt s E ∗ srvServeFacts s E cfg ∗
    srvBemuReader s ∗
    srvPeerCtl γn s id ∗ srvLeaseRd s E m ∗
    -- (restart walk G5, ledger 2026-12-11) at `K = true` the stop right at some escrow `Img`: a crash-mode `Start`
    -- escrows the stop's leftovers (`stopCleanupImage.specCrash`), not the stopped member's image
    (∃ (dd : GoString) (w : GName),
      bif K then iprop(∃ Img : IProp GF, srvStopRightG s E ρ dd Img (srvStopReqK (wt && K) s E ρ dd w))
      else srvStopRight s E ρ.rd.raft.raft ρ id dd (srvStopReqK (wt && K) s E ρ dd w)) ∗
    srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false)

/-- At `K = false`, `memberUpLK` is `memberUpL`. -/
theorem memberUpLK_false (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (m : lease.Mode) (γl : GName) :
    memberUpLK (GF := GF) false s ρ E₀ lg γn id m γl true ⊢ memberUpL s ρ E₀ lg γn id m γl := by
  iintro H
  iunfold memberUpLK at H
  iunfold memberUpL
  icases H with ⟨%E, %cfg, %γw, %HE, Hstk, Hvp, Hrs, Hcvo, Hreq, Hrd, Hlb, Hgo, Hlr, Hrr, Hwb, Hsf, Hbemu, Hpc, Hlrd,
    ⟨%dd, %w, Hright⟩, #Hcca⟩
  iexists E, cfg, γw
  isplitr
  · ipureintro; exact HE
  isplitl [Hstk]
  · iexact Hstk
  isplitl [Hvp]
  · iexact Hvp
  isplitl [Hrs]
  · iexact Hrs
  isplitl [Hcvo]
  · iexact Hcvo
  iframe Hreq Hrd Hlb Hgo Hlr Hrr Hwb Hsf Hbemu Hpc Hlrd Hcca
  iexists dd
  simp only [srvStopReqK, Bool.and_false, Bool.cond_false]
  iexact Hright

/-- `memberUpL` is `memberUpLK false` (the converse of `memberUpLK_false`; any `w`: the request at `false` names
none). -/
theorem memberUpL_K (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (m : lease.Mode) (γl : GName) :
    memberUpL (GF := GF) s ρ E₀ lg γn id m γl ⊢ memberUpLK false s ρ E₀ lg γn id m γl true := by
  iintro H
  iunfold memberUpL at H
  iunfold memberUpLK
  icases H with ⟨%E, %cfg, %γw, %HE, Hstk, Hvp, Hrs, Hcvo, Hreq, Hrd, Hlb, Hgo, Hlr, Hrr, Hwb, Hsf, Hbemu, Hpc, Hlrd,
    ⟨%dd, Hright⟩, #Hcca⟩
  iexists E, cfg, γw
  isplitr
  · ipureintro; exact HE
  isplitl [Hstk]
  · iexact Hstk
  isplitl [Hvp]
  · iexact Hvp
  isplitl [Hrs]
  · iexact Hrs
  isplitl [Hcvo]
  · iexact Hcvo
  iframe Hreq Hrd Hlb Hgo Hlr Hrr Hwb Hsf Hbemu Hpc Hlrd Hcca
  iexists dd, 0
  simp only [srvStopReqK, Bool.and_false, Bool.cond_false]
  iexact Hright

/-- **`memberUpL_req` at `K`**: the request view split off `memberUpLK`, with (#85 S2) the peer routes' footprint
`srvPeerServeOk` at the same names, and the reader slot of `s.lgMu` lent (`NewPeerHandler_dist`'s, given back). -/
theorem memberUpLK_req (K : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (lm : lease.Mode) (γl : GName) {wt : Bool} :
    memberUpLK (GF := GF) K s ρ E₀ lg γn id lm γl wt ⊢
      (srvLgReader s -∗ memberUpLK K s ρ E₀ lg γn id lm γl wt) ∗ srvLgReader s ∗
      ∃ (on : Bool) (E : apply.AEnv GF) (ρ' : ReqNames), isServerReqM on s E ρ' ∗ srvPeerServeOk s E ρ' := by
  iintro H
  iunfold memberUpLK at H
  icases H with ⟨%E, %cfg, %γw, %HE, #Hpool, #Hvp, #Hrs, #Hcvo, #Hreq, #Hrd, #Hlb, Hgo, Hlg, Hrr, Hwb, Hsf, Hbemu, Hpc, #Hlrd,
    Hright, #Hcca⟩
  ihave #Hl := srvLeaseRd_lessorRd s E lm $$ Hlrd
  icases Hl with ⟨#Hl1, #Hl2⟩
  isplitl [Hgo Hrr Hwb Hsf Hbemu Hpc Hright]
  · iintro Hlg
    iunfold memberUpLK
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

/-- `memberUpLK_req` with the request names' read names those of the row (`ρ'` is `ρ` up to its wait registry; #99 boot8). -/
theorem memberUpLK_reqRd (K : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (lm : lease.Mode) (γl : GName) {wt : Bool} :
    memberUpLK (GF := GF) K s ρ E₀ lg γn id lm γl wt ⊢
      (srvLgReader s -∗ memberUpLK K s ρ E₀ lg γn id lm γl wt) ∗ srvLgReader s ∗
      ∃ (on : Bool) (E : apply.AEnv GF) (ρ' : ReqNames), ⌜ρ'.rd = ρ.rd⌝ ∗ isServerReqM on s E ρ' ∗ srvPeerServeOk s E ρ' := by
  iintro H
  iunfold memberUpLK at H
  icases H with ⟨%E, %cfg, %γw, %HE, #Hpool, #Hvp, #Hrs, #Hcvo, #Hreq, #Hrd, #Hlb, Hgo, Hlg, Hrr, Hwb, Hsf, Hbemu, Hpc, #Hlrd,
    Hright, #Hcca⟩
  ihave #Hl := srvLeaseRd_lessorRd s E lm $$ Hlrd
  icases Hl with ⟨#Hl1, #Hl2⟩
  isplitl [Hgo Hrr Hwb Hsf Hbemu Hpc Hright]
  · iintro Hlg
    iunfold memberUpLK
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

/-- **`memberBuilt` with the lessor at `γl`** (F7 step 2): `etcdstart.memberBuilt`'s body verbatim, and
`mvcc.api.mvccLeases E.γ = γl` for its environment `E` (`NewServer.specGAt`'s post); `Start` turns it into
`memberUpL` (`etcdstart.wp_Start_builtL`). -/
def memberBuiltL (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (N : Nat) (served : Bool) (m : lease.Mode) (γl : GName) : IProp GF :=
  iprop(∃ (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
      (γrn : RNNames GF) (b : GoInterface) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
      (γk : GName) (τ : SrvTr GF) (γa : auth.AuthNames),
    ⌜envAgree E E₀ ∧ E.authMode = .on γa ∧ ρ.rd.kv.au = false ∧ cfg.Logger' = lg ∧
      (cfg.TracerOptions' = slice.nil ∧ cfg.EnableDistributedTracing' = false ∧ cfg.EnableGRPCGateway' = false) ∧
      cfg.WatchProgressNotifyInterval' = 0 ∧ mvcc.api.mvccLeases E.γ = γl ∧ cfg.MaxTxnOps' = W64 128⌝ ∗
    srvServeStock s E ∗
    srvWatchBuilt s E ∗
    isServerBuiltM s γA ci TM E ρ ρ.rd
      (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk))
      γrn b (W64 0) (W64 0) (W64 0) bootKVOn N ∗
    srvServeBuilt s E cfg ∗ srvSVRes s E ∗ srvMonitorsOff s ∗ srvMonitorRes s ∗
    srvReadyCloser s E ∗ srvNetMember γn s id τ ∗ srvTrTok γn τ ∗
    memberPeerServeRes γn τ served ∗
    srvLeaseRd s E m ∗ srvStop.keep s cfg E γrn γk ∗
    -- (#84 part 2, B, 2026-12-05) the TLS fallback off, for `memberUpL`
    srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false)

end defs

section defsL
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **`memberUpOn` with the lessor at `γl`** (PROPOSED, F7 review C's F2, 2026-11-26; F2's `memberUpL`
with auth on): `memberUpOn`'s body, at the lease mode `m`, with the gRPC run pool for the raw stocks (as `memberUpL`, #85 S3), and `mvcc.api.mvccLeases E.γ = γl` for its
environment `E` (the name the lessor was made at: `NewServer.specG_dist_proposed`'s `γl`, P-L1). The request and
read views are at the auth slot `AuthC.on γa`'s mode (`(AuthC.on γa).isOn`, which is `true`: `memberUpOnL_eq`). -/
def memberUpOnL (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (γa : auth.AuthNames) (m : lease.Mode) (γl : GName)
    -- (etcd-grove#94 pinH interp-reach, 2026-12-16) the member's place in the network, `srvPeerCtl` by default; `Serve_dist`
    -- takes only its process fact (`Serve_dist.specN`)
    (PC : IProp GF := srvPeerCtl γn s id)
    -- (etcd-grove#94 interp-reach servedist, 2026-12-19) the member's lease part, as `memberUpL`'s `LR`
    (LR : Loc → apply.AEnv GF → lease.Mode → IProp GF := fun s E m => srvLeaseRd s E m) : IProp GF :=
  iprop(∃ (E : apply.AEnv GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γw : GName),
    ⌜envAgree E E₀ ∧ E.authMode = .on γa ∧ cfg.Logger' = lg ∧ (cfg.TracerOptions' = slice.nil ∧ cfg.EnableDistributedTracing' = false ∧ cfg.EnableGRPCGateway' = false) ∧
      cfg.WatchProgressNotifyInterval' = 0 ∧ mvcc.api.mvccLeases E.γ = γl ∧ cfg.MaxTxnOps' = W64 128⌝ ∗
    srvRunPool s E ρ.rd ∗ srvVerPool s E ∗ srvRevokeBuilt s E ∗ clusterVersionOk s ∗
    isServerReqM (AuthC.on γa).isOn s E { ρ with wait := γw } ∗ isServerReadM (AuthC.on γa).isOn s E ρ.rd ∗
    srvAuthLb s E ∗
    srvGoRes s ∗ srvLgReader s ∗
    memberReadSlots s ρ.rd ∗
    srvWatchBuilt s E ∗ srvServeFacts s E cfg ∗
    srvBemuReader s ∗
    PC ∗
    □ (srvTLSId s -∗ False) ∗ srvAuthStoreOn s E.authMode E.RD ∗
    -- (etcd-grove#98 Serve_dist P1, 2026-12-19) the token registry of the member's raft log at its token map:
    -- every token the simple provider issued is backed by a committed Authenticate entry (`tokRegistry_R1Upd`)
    tokRegistry ρ.rd.raft γa.tok ∗
    LR s E m)

/-- **`memberUpOnL`'s body with the views at a mode `b` that is `true`** (the F9 AuthC-slot refactor,
2026-11-26): the definition before it (the views at the literal `true`), so `memberUpOnL` means what it meant
(`Serve_dist`'s auth-on premise unchanged). By `rfl`: `(AuthC.on γa).isOn` is `true` by definition. -/
theorem memberUpOnL_eq (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (γa : auth.AuthNames) (m : lease.Mode) (γl : GName) (b : Bool) (hb : b = true) :
    memberUpOnL s ρ E₀ lg γn id γa m γl =
      iprop(∃ (E : apply.AEnv GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γw : GName),
        ⌜envAgree E E₀ ∧ E.authMode = .on γa ∧ cfg.Logger' = lg ∧ (cfg.TracerOptions' = slice.nil ∧ cfg.EnableDistributedTracing' = false ∧ cfg.EnableGRPCGateway' = false) ∧
          cfg.WatchProgressNotifyInterval' = 0 ∧ mvcc.api.mvccLeases E.γ = γl ∧ cfg.MaxTxnOps' = W64 128⌝ ∗
        srvRunPool s E ρ.rd ∗ srvVerPool s E ∗ srvRevokeBuilt s E ∗ clusterVersionOk s ∗
        isServerReqM b s E { ρ with wait := γw } ∗ isServerReadM b s E ρ.rd ∗ srvAuthLb s E ∗
        srvGoRes s ∗ srvLgReader s ∗
        memberReadSlots s ρ.rd ∗
        srvWatchBuilt s E ∗ srvServeFacts s E cfg ∗
        srvBemuReader s ∗
        srvPeerCtl γn s id ∗
        □ (srvTLSId s -∗ False) ∗ srvAuthStoreOn s E.authMode E.RD ∗
        tokRegistry ρ.rd.raft γa.tok ∗
        srvLeaseRd s E m) := by
  subst hb; rfl

open Iris.ProofMode in
/-- (etcd-grove#94 pinH interp-reach, 2026-12-16) The peer control gives the member's process fact
(`Serve_dist.specN`'s `PC`): `srvNetMember`'s first conjunct. -/
theorem srvPeerCtl_procOk (γn : NetNames GF) (s : Loc) (id : w64) :
    srvPeerCtl γn s id ⊢ iprop(∃ γd, srvProcOk γn s id γd) := by
  unfold srvPeerCtl srvNetMember
  iintro ⟨%τ, ⟨Hp, -⟩, -⟩
  iexact Hp

/-- `memberUpL` is monotone in its peer-control slot `PC`. -/
theorem memberUpL_PC_mono (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (m : lease.Mode) (γl : GName) {P P' : IProp GF} (h : P ⊢ P') :
    memberUpL s ρ E₀ lg γn id m γl (PC := P) ⊢ memberUpL s ρ E₀ lg γn id m γl (PC := P') := by
  unfold memberUpL
  refine Iris.BI.exists_mono fun _ => Iris.BI.exists_mono fun _ => Iris.BI.exists_mono fun _ => ?_
  -- the fourteen conjuncts before the slot, then the slot
  iterate 14 refine Iris.BI.sep_mono_right ?_
  exact Iris.BI.sep_mono_left h

/-- `memberUpOnL` is monotone in its peer-control slot `PC`. -/
theorem memberUpOnL_PC_mono (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (γa : auth.AuthNames) (m : lease.Mode) (γl : GName) {P P' : IProp GF} (h : P ⊢ P') :
    memberUpOnL s ρ E₀ lg γn id γa m γl (PC := P) ⊢ memberUpOnL s ρ E₀ lg γn id γa m γl (PC := P') := by
  unfold memberUpOnL
  refine Iris.BI.exists_mono fun _ => Iris.BI.exists_mono fun _ => Iris.BI.exists_mono fun _ => ?_
  -- the fourteen conjuncts before the slot, then the slot
  iterate 14 refine Iris.BI.sep_mono_right ?_
  exact Iris.BI.sep_mono_left h

/-- **The member's lease part, read-only** (etcd-grove#94 interp-reach servedist, 2026-12-19; ledger of that date):
`srvLeaseRd`'s content as facts: the peers' round tripper `srvPeerRt` (which the keep-alive's renewals forward through;
dropped from 2026-12-19 until the keep-alive stream entered the table, ledger 2026-12-21), the lessor's reader side and
reader pool, its mode, and its first snapshot, empty or (mode `none` only) any. `Serve_dist`'s member holds this
(`memberUpL`'s `LR`); `srvLeaseRd` gives it (`srvLeaseRd_N`). -/
def srvLeaseRdN (s : Loc) (E : apply.AEnv GF) (m : lease.Mode) : IProp GF :=
  iprop(srvPeerRt s ∗ srvLessorRd s (mvcc.api.mvccLeases E.γ) ∗ lease.lessorRdPool (mvcc.api.mvccLeases E.γ) ∗
    lease.lessorModeIs (mvcc.api.mvccLeases E.γ) (decide (m = .mono)) ∗
    ∃ σ₀ : lease.LSnap, ⌜σ₀ = (∅, ∅, ∅) ∨ m = .none⌝ ∗ lease.lessorAt (mvcc.api.mvccLeases E.γ) 0 σ₀)

open Iris.ProofMode in
/-- `srvLeaseRd` gives `srvLeaseRdN` (drops the peers' round tripper). -/
theorem srvLeaseRd_N (s : Loc) (E : apply.AEnv GF) (m : lease.Mode) :
    srvLeaseRd (GF := GF) s E m ⊢ srvLeaseRdN s E m := by
  unfold srvLeaseRd srvLeaseRdN
  iintro ⟨%on, #H | ⟨%Hm, %σ₀, #H⟩⟩
  · ihave #Ha := lease.srvInv_at_empty s E m $$ H
    ihave #Hrt := lease.srvInvAt_peerRt s E m _ $$ Ha
    ihave ⟨#Hr, #Hp⟩ := lease.srvInvAt_lessorRd s E m _ $$ Ha
    ihave #Hmo := lease.srvInvAt_mode s E m _ $$ Ha
    ihave #Hf := lease.srvInvAt_first s E m _ $$ Ha
    iframe Hrt Hr Hp Hmo
    iexists (∅, ∅, ∅)
    iframe Hf
    ipureintro; exact Or.inl rfl
  · ihave #Hrt := lease.srvInvAt_peerRt s E m σ₀ $$ H
    ihave ⟨#Hr, #Hp⟩ := lease.srvInvAt_lessorRd s E m σ₀ $$ H
    ihave #Hmo := lease.srvInvAt_mode s E m σ₀ $$ H
    ihave #Hf := lease.srvInvAt_first s E m σ₀ $$ H
    iframe Hrt Hr Hp Hmo
    iexists σ₀
    iframe Hf
    ipureintro; exact Or.inr Hm

/-- `memberUpL` is monotone in its lease slot `LR`. -/
theorem memberUpL_LR_mono (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (m : lease.Mode) (γl : GName) (P : IProp GF) {L L' : Loc → apply.AEnv GF → lease.Mode → IProp GF}
    (h : ∀ E, L s E m ⊢ L' s E m) :
    memberUpL s ρ E₀ lg γn id m γl (PC := P) (LR := L) ⊢ memberUpL s ρ E₀ lg γn id m γl (PC := P) (LR := L') := by
  unfold memberUpL
  refine Iris.BI.exists_mono fun E => Iris.BI.exists_mono fun _ => Iris.BI.exists_mono fun _ => ?_
  -- the fourteen conjuncts before the peer-control slot, the slot, then the lease slot
  iterate 15 refine Iris.BI.sep_mono_right ?_
  exact Iris.BI.sep_mono_left (h E)

/-- `memberUpOnL` is monotone in its lease slot `LR`. -/
theorem memberUpOnL_LR_mono (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (γa : auth.AuthNames) (m : lease.Mode) (γl : GName) (P : IProp GF) {L L' : Loc → apply.AEnv GF → lease.Mode → IProp GF}
    (h : ∀ E, L s E m ⊢ L' s E m) :
    memberUpOnL s ρ E₀ lg γn id γa m γl (PC := P) (LR := L) ⊢
      memberUpOnL s ρ E₀ lg γn id γa m γl (PC := P) (LR := L') := by
  unfold memberUpOnL
  refine Iris.BI.exists_mono fun E => Iris.BI.exists_mono fun _ => Iris.BI.exists_mono fun _ => ?_
  -- the fourteen conjuncts before the peer-control slot, the slot, the TLS and auth-store facts, the token registry,
  -- then the lease slot
  iterate 18 refine Iris.BI.sep_mono_right ?_
  exact h E

end defsL

end etcdstart
end EtcdGrove
end Perennial
