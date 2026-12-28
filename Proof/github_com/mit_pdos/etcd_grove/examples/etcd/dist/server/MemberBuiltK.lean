/- Lean-first (no Rocq counterpart).

# `etcd/dist/server`: a built member at the run's keep mode `K` (P4-8, `notes/etcd-crash-t7.md` § "P4-8")

`etcdstart.memberBuiltL` holds the built server as `isServerBuilt … ∗ srvStop.keep`, which `Start` (in
`etcdstart.wp_Start_builtL`) turns into `isServerBuiltC (.on γa) … rnWalTokL` (`isServerBuiltM_C`, `srvStop.slot_intro`;
no-mode N3 m5a: until then `isServerBuiltC .off`, `isServerBuilt_offC`):
`Start.spec` at `K = false`. A crash boot starts its server at `K = true` (`isServerBuiltC_of_gapK`). Here the
member's rows at a mode `K`, with the built server already in `Start`'s form:

* `memberBuiltLK K …`: `memberBuiltL`'s rows, the built row `∃ Er at₀ c₀ x₀ γa, isServerBuiltC (.on γa) …
  (rnWalTokLM K …)` with `E.authMode = .on γa` and `ρ.rd.kv.au = false`, and no stop keep (the slot is made before; at `K = false` by `memberBuiltL_K`);
* `memberBuiltLK_split`: `memberBuiltL_split` at `K`;
* `wp_Start_builtLK`: `Start` at `K`, from `memberBuiltLK K` to `memberUpL`, or to `stopUp` for a caller that will stop the
  member (2026-12-27; until then to `memberUpLK K`, whose stop right was at the request `srvStopReqK K`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MemberSplit

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section builtK
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **`memberBuiltL` at the run's keep mode `K`** (see the file header): its rows, the built server in `Start`'s
form `isServerBuiltC (.on γa) … (rnWalTokLM K …)` (the deployment's auth setting off, `ρ.rd.kv.au = false`), no stop
keep. -/
def memberBuiltLK (K : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (N : Nat) (served : Bool) (m : lease.Mode) (γl : GName) : IProp GF :=
  iprop(∃ (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
      (γrn : RNNames GF) (b : GoInterface) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
      (τ : SrvTr GF) (Er : RNEnv GF) (at₀ c₀ : w64) (x₀ : apply.ApplyKV) (γa : auth.AuthNames) (k0 : Nat),
    ⌜envAgree E E₀ ∧ E.authMode = .on γa ∧ ρ.rd.kv.au = false ∧ cfg.Logger' = lg ∧
      (cfg.TracerOptions' = slice.nil ∧ cfg.EnableDistributedTracing' = false ∧ cfg.EnableGRPCGateway' = false) ∧
      cfg.WatchProgressNotifyInterval' = 0 ∧ mvcc.api.mvccLeases E.γ = γl ∧ cfg.MaxTxnOps' = W64 128⌝ ∗
    srvWatchBuilt s E ∗
    isServerBuiltC (.on γa) s γA ci TM E ρ ρ.rd k0 Er γrn b (W64 0) at₀ c₀ x₀ N (rnWalTokLM K γrn (srvRAddr s)) ∗
    srvServeBuilt s E cfg ∗ srvSVRes s E ∗ srvMonitorsRun s E ρ.rd true ∗ srvMonitorRes s ∗
    srvReadyCloser s E ∗ srvNetMember γn s id τ ∗ srvTrTok γn τ ∗
    memberPeerServeRes γn τ served ∗
    srvLeaseRd s E m ∗ srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false)

/-- `memberBuiltL` is `memberBuiltLK false`, after `isServerBuiltM_C` at the stop keep's slot. -/
theorem memberBuiltL_K (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (N : Nat) (sv : Bool) (m : lease.Mode) (γl : GName) :
    memberBuiltL (GF := GF) s ρ E₀ lg γn id N sv m γl ={⊤}=∗ memberBuiltLK false s ρ E₀ lg γn id N sv m γl := by
  iintro Hmb
  iunfold memberBuiltL at Hmb
  icases Hmb with ⟨%γA, %ci, %TM, %E, %γrn, %b, %cfg, %γk, %τ, %γa, %HE, Hstk, Hwb, Hsb, Hserve, Hsv, Hoff,
    Hlgm, Hrc, Hnm, Htokp, Hps, Hlr, Hkeep, #Hcca⟩
  have hB := isServerBuiltM_C (GF := GF) γa s γA ci TM E ρ ρ.rd
    (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk)) γrn b
    (W64 0) (W64 0) (W64 0) bootKVOn N (hC := HE.2.1)
  ihave Hsb := hB $$ [Hsb Hkeep]
  · iframe Hsb
    iapply (srvStop.slot_intro (γk := γk)
      (Er := srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk))
      (h := by rfl)) $$ Hkeep
  -- (#99 boot2) the hash monitors off: a run configuration (#99 boot4: with the pool, from the stocks)
  ihave Hoff := srvMonitorsRun_of_offPool s E ρ.rd $$ [Hoff Hstk]
  · isplitl [Hoff]
    · iexact Hoff
    iexact Hstk
  imodintro
  iunfold memberBuiltLK
  iexists γA, ci, TM, E, γrn, b, cfg, τ,
    (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk)), (W64 0), (W64 0),
    bootKVOn, γa, ρ.rd.raft.raft.boot.length
  isplitr
  · ipureintro; exact HE
  isplitl [Hwb]
  · iexact Hwb
  isplitl [Hsb]
  · simp only [rnWalTokLM, Bool.cond_false]
    iexact Hsb
  iframe Hcca
  iframe

/-- **`memberBuiltL` with the hash monitors' run configuration** (#99 boot6, 2026-12-19): `memberBuiltL`'s rows with
`srvMonitorsRun s E ρ.rd true` (the serving stocks, the checks off or running) in place of the raw serving stock and
`srvMonitorsOff`: the dist member's, whose checks are as `deployment.ServerCfg` says (`MainLogger`). -/
def memberBuiltLR (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (N : Nat) (served : Bool) (m : lease.Mode) (γl : GName) : IProp GF :=
  iprop(∃ (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
      (γrn : RNNames GF) (b : GoInterface) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
      (γk : GName) (τ : SrvTr GF) (γa : auth.AuthNames),
    ⌜envAgree E E₀ ∧ E.authMode = .on γa ∧ ρ.rd.kv.au = false ∧ cfg.Logger' = lg ∧
      (cfg.TracerOptions' = slice.nil ∧ cfg.EnableDistributedTracing' = false ∧ cfg.EnableGRPCGateway' = false) ∧
      cfg.WatchProgressNotifyInterval' = 0 ∧ mvcc.api.mvccLeases E.γ = γl ∧ cfg.MaxTxnOps' = W64 128⌝ ∗
    srvWatchBuilt s E ∗
    isServerBuiltM s γA ci TM E ρ ρ.rd
      (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk))
      γrn b (W64 0) (W64 0) (W64 0) bootKVOn N ∗
    srvServeBuilt s E cfg ∗ srvSVRes s E ∗ srvMonitorsRun s E ρ.rd true ∗ srvMonitorRes s ∗
    srvReadyCloser s E ∗ srvNetMember γn s id τ ∗ srvTrTok γn τ ∗
    memberPeerServeRes γn τ served ∗
    srvLeaseRd s E m ∗ srvStop.keep s cfg E γrn γk ∗
    -- (#84 part 2, B, 2026-12-05) the TLS fallback off, for `memberUpL`
    srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false)

/-- `memberBuiltLR` is `memberBuiltLK false`, as `memberBuiltL_K`. -/
theorem memberBuiltLR_K (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (N : Nat) (sv : Bool) (m : lease.Mode) (γl : GName) :
    memberBuiltLR (GF := GF) s ρ E₀ lg γn id N sv m γl ={⊤}=∗ memberBuiltLK false s ρ E₀ lg γn id N sv m γl := by
  iintro Hmb
  iunfold memberBuiltLR at Hmb
  icases Hmb with ⟨%γA, %ci, %TM, %E, %γrn, %b, %cfg, %γk, %τ, %γa, %HE, Hwb, Hsb, Hserve, Hsv, Hoff,
    Hlgm, Hrc, Hnm, Htokp, Hps, Hlr, Hkeep, #Hcca⟩
  have hB := isServerBuiltM_C (GF := GF) γa s γA ci TM E ρ ρ.rd
    (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk)) γrn b
    (W64 0) (W64 0) (W64 0) bootKVOn N (hC := HE.2.1)
  ihave Hsb := hB $$ [Hsb Hkeep]
  · iframe Hsb
    iapply (srvStop.slot_intro (γk := γk)
      (Er := srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk))
      (h := by rfl)) $$ Hkeep
  imodintro
  iunfold memberBuiltLK
  iexists γA, ci, TM, E, γrn, b, cfg, τ,
    (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk)), (W64 0), (W64 0),
    bootKVOn, γa, ρ.rd.raft.raft.boot.length
  isplitr
  · ipureintro; exact HE
  isplitl [Hwb]
  · iexact Hwb
  isplitl [Hsb]
  · simp only [rnWalTokLM, Bool.cond_false]
    iexact Hsb
  iframe Hcca
  iframe

/-- **`memberBuiltL_split` at `K`**: the same split of `memberBuiltLK`. -/
theorem memberBuiltLK_split (K : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc)
    (γn : NetNames GF) (id : w64) (N : Nat) (lm : lease.Mode) (γl : GName) :
    memberBuiltLK (GF := GF) K s ρ E₀ lg γn id N false lm γl ⊢
      memberBuiltLK K s ρ E₀ lg γn id N true lm γl ∗ srvReadyRecv s ∗
      ∃ τ : SrvTr GF, srvNetMember γn s id τ ∗
        [∗list] _x ∈ List.replicate http.httpProcSlots (), srvServeRes γn τ := by
  iintro H
  iunfold memberBuiltLK at H
  icases H with ⟨%γA, %ci, %TM, %E, %γrn, %b, %cfg, %τ, %Er, %at₀, %c₀, %x₀, %γa, %k0, %HE, Hwb, Hsb, Hserve,
    Hsv, Hoff, Hmr, Hrc, #Hnm, Htokp, Hps, Hlr, #Hcca⟩
  ihave Hps := memberPeerServeRes_false γn τ $$ Hps
  iunfold srvReadyCloser at Hrc
  icases Hrc with ⟨Hrch, Hrc⟩
  icases srvReadyCh_recv s $$ Hrch with ⟨Hrch, #Hrr⟩
  isplitl [Hwb Hsb Hserve Hsv Hoff Hmr Hrch Hrc Htokp Hlr]
  · iunfold memberBuiltLK
    iexists γA, ci, TM, E, γrn, b, cfg, τ, Er, at₀, c₀, x₀, γa, k0
    isplitr
    · ipureintro; exact HE
    isplitl [Hwb]
    · iexact Hwb
    isplitl [Hsb]
    · iexact Hsb
    isplitl [Hserve]
    · iexact Hserve
    isplitl [Hsv]
    · iexact Hsv
    isplitl [Hoff]
    · iexact Hoff
    isplitl [Hmr]
    · iexact Hmr
    isplitl [Hrch Hrc]
    · iunfold srvReadyCloser
      isplitl [Hrch]
      · iexact Hrch
      iexact Hrc
    isplitr
    · iexact Hnm
    isplitl [Htokp]
    · iexact Htokp
    isplitr
    · iapply memberPeerServeRes_true γn τ
    isplitl [Hlr]
    · iexact Hlr
    iexact Hcca
  · isplitr
    · iexact Hrr
    iexists τ
    isplitr
    · iexact Hnm
    iexact Hps

/-- **`wp_Start_builtL` at `K`**: `Start.spec` at `K`, from `memberBuiltLK K` to `memberUpL`. (#102 item 6, 2026-12-27)
`st`: the caller will stop the member instead of serving it (`stopUp`), at `K = false`, with its data directory's record.
(At `K = true` the plain start's stop request carries the WAL's stop claim, which this row does not have.) -/
theorem wp_Start_builtLK (wp_Start : EtcdServer.Start.spec (GF := GF) (hG := hG) (pool := true)) (K : Bool)
    (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF) (id : w64)
    (N : Nat) (sv : Bool) (HrbN : receiptBound GF ≤ N + 1) (m : lease.Mode) (γl : GName)
    (Hrb48 : receiptBound GF ≤ 2 ^ 48) (st : Bool := false) (hst : st = true → K = false := by intro h; cases h) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        memberBuiltLK K s ρ E₀ lg γn id N sv m γl ∗ (⌜st = true⌝ → ∃ dd : GoString, srvDataDir s dd) ∗ threadTok }}
      (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Start")) (Val #()))
    {{ RET #(); (bif st then stopUp s ρ else memberUpL s ρ E₀ lg γn id m γl) ∗ srvReadyBoot s ρ }} := by
  iintro %Φ ⟨#Psrv, Hmb, Hdir, Htok⟩ HΦ
  iunfold memberBuiltLK at Hmb
  icases Hmb with ⟨%γA, %ci, %TM, %E, %γrn, %b, %cfg, %τ, %Er, %at₀, %c₀, %x₀, %γa, %k0, %HE, #Hwb, Hsb, Hserve,
    Hsv, Hoff, Hlgm, Hrc, #Hnm, Htokp, -, #Hlr, #Hcca⟩
  obtain ⟨hagree, hγa, hau, hcl, hct, hcw, hγl, hmto⟩ := HE
  iunfold srvServeBuilt at Hserve
  icases Hserve with ⟨#Hsf, Hbemu, Hlg1, Hlg2⟩
  ihave #HexReady := srvExpiryReady_off s E ρ (fun _ => hau)
  have h' := wp_Start K (!st) s γA ci TM γa E ρ ρ.rd k0 Er γrn b (W64 0) at₀ c₀ x₀ N
  -- (P10) `Start.spec` at the plain mode: the construction premise and the stop right as before
  simp only [isServerBuiltCL_none, srvStopImgL_none, Option.isNone_none] at h'
  -- the server's member id is the member's (`srvNetMember`'s)
  icases isServerBuiltC_mid (.on γa) s γA ci TM E ρ ρ.rd Er γrn b (W64 0) at₀ c₀ x₀ N
    (rnWalTokLM K γrn (srvRAddr s)) $$ Hsb with ⟨Hsb, #HmidS, -⟩
  -- (#85 h36) the server's `ClusterVersion()` contract, kept for the peer `/version` route
  icases isServerBuiltC_cv (.on γa) s γA ci TM E ρ ρ.rd Er γrn b (W64 0) at₀ c₀ x₀ N
    (rnWalTokLM K γrn (srvRAddr s)) $$ Hsb with ⟨Hsb, #Hcvo⟩
  ihave #Hnm' := Hnm
  iunfold srvNetMember at Hnm'
  icases Hnm' with ⟨⟨%γdp, #Hpok⟩, -⟩
  iunfold srvProcOk at Hpok
  icases Hpok with ⟨%lp, %cp, %stp, %γrp, -, -, #Hmidp, -⟩
  icombine HmidS Hmidp gives %Hideq
  subst Hideq
  -- (#85 S3: an update after `Start` returns, to build the run pool)
  iapply wp_fupd
  wp_apply h' $$ [Hoff Hsb Htok Hlg1 Hlg2 Hsv Hlgm Hrc] as ⟨%γw, #Hreq, #Hrd, ⟨#Hlb, #Hrboot⟩, Hgo, Hlg3, Hsr, -, Hright⟩
  · iframe; iframe #
    ipureintro; exact ⟨hγa, Hrb48, HrbN, by trivial⟩
  icases srvStartReaders_onM s E ρ.rd $$ Hsr with ⟨Hrslots, ⟨#Hpools, #Hrvb⟩, -⟩
  imodintro
  iapply HΦ
  iframe Hrboot
  cases st
  rotate_left
  · -- the caller will stop it
    obtain rfl := hst rfl
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.cond_true, srvStopReqK, Bool.and_false, Bool.cond_false]
    icases Hright with ⟨%γg, %dd, -, Hright⟩
    ihave ⟨%ddr, #Hdir⟩ := Hdir $$ %trivial
    ihave #Hl := srvLeaseRd_lessorRd s E m $$ Hlr
    icases Hl with ⟨#Hl1, #Hl2⟩
    iapply stopUp_intro s ρ E γw γg dd ddr
    rw [show ρ.kv.au = false from hau]
    iframe Hreq Hrd Hlb Hrvb Hpools Hcvo Hl1 Hl2 Hcca Hgo Hlg3 Hdir
    isplitr
    · iintro !> %h; cases h
    iexact Hright
  simp only [Bool.not_false, Bool.cond_false]
  ihave ⟨#Hrp, #Hvp⟩ := (srvReqPools_never s E ρ.rd).1 $$ Hpools
  iunfold memberUpL
  iexists E, cfg, γw
  isplitr
  · ipureintro; exact ⟨hagree, hau, ⟨γa, hγa⟩, hcl, hct, hcw, hγl, hmto⟩
  iframe Hreq Hrd Hlb
  iframe
  iframe #
  iunfold srvPeerCtl
  iexists τ
  iframe Hnm Htokp

end builtK

end etcd_dist
end EtcdGrove
end Perennial

end
