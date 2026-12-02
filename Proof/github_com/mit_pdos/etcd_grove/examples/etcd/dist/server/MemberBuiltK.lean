/- Lean-first (no Rocq counterpart).

# `etcd/dist/server`: a built member at the run's keep mode `K` (P4-8, `notes/etcd-crash-t7.md` § "P4-8")

`etcdstart.memberBuiltL` holds the built server as `isServerBuilt … ∗ srvStop.keep`, which `Start` (in
`etcdstart.wp_Start_builtL`) turns into `isServerBuiltC .off … rnWalTokL` (`isServerBuilt_offC`, `srvStop.slot_intro`):
`Start.spec` at `K = false`. A crash boot starts its server at `K = true` (`isServerBuiltC_of_gapK`). Here the
member's rows at a mode `K`, with the built server already in `Start`'s form:

* `memberBuiltLK K …`: `memberBuiltL`'s rows, the built row `∃ Er at₀ c₀ x₀, isServerBuiltC .off … (rnWalTokLM K …)`
  with `E.authMode = .off`, and no stop keep (the slot is made before; at `K = false` by `memberBuiltL_K`);
* `memberUpLK K …`: `memberUpL`'s rows, the stop right at `Start`'s request `srvStopReqK K … w` (some `w`); at
  `K = false` it is `memberUpL` (`memberUpLK_false`). **At `K = true` it is not `memberUpL`**: the stop right's
  channel carries `srvStopReq ∗ token w`, and nothing turns it into `memberUpL`'s (`srvStopReq` alone);
* `memberBuiltLK_split`, `memberUpLK_req`: `memberBuiltL_split`, `memberUpL_req` at `K`;
* `wp_Start_builtLK`: `Start` at `K`, from `memberBuiltLK K` to `memberUpLK K`.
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

/-- **`memberUpL` at the run's keep mode `K`** (see the file header): the stop right at `srvStopReqK K … w`. -/
def memberUpLK (K : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (m : lease.Mode) (γl : GName) : IProp GF :=
  iprop(∃ (E : apply.AEnv GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γw : GName),
    ⌜envAgree E E₀ ∧ E.authOn = false ∧ cfg.Logger' = lg ∧ cfg.TracerOptions' = slice.nil ∧
      cfg.WatchProgressNotifyInterval' = 0 ∧ mvcc.api.mvccLeases E.γ = γl⌝ ∗
    srvServeStock s E ∗ srvRunReadStock s ρ.rd ∗
    isServerReq s E { ρ with wait := γw } ∗ isServerRead s E ρ.rd ∗ srvGoRes s ∗ srvLgReader s ∗
    ([∗list] _x ∈ List.replicate memberReadN (), srvReadReader s ρ.rd) ∗
    srvWatchBuilt s E ∗ srvServeFacts s E cfg ∗
    srvBemuReader s ∗
    srvPeerCtl γn s id ∗ srvLeaseRd s E m ∗
    (∃ (dd : GoString) (w : GName), srvStopRight s E ρ.rd.raft.raft ρ id dd (srvStopReqK K s E ρ dd w)))

/-- At `K = false`, `memberUpLK` is `memberUpL`. -/
theorem memberUpLK_false (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (m : lease.Mode) (γl : GName) :
    memberUpLK (GF := GF) false s ρ E₀ lg γn id m γl ⊢ memberUpL s ρ E₀ lg γn id m γl := by
  iintro H
  iunfold memberUpLK at H
  iunfold memberUpL
  icases H with ⟨%E, %cfg, %γw, %HE, Hstk, Hrs, Hreq, Hrd, Hgo, Hlr, Hrr, Hwb, Hsf, Hbemu, Hpc, Hlrd,
    %dd, %w, Hright⟩
  iexists E, cfg, γw
  isplitr
  · ipureintro; exact HE
  isplitl [Hstk]
  · iexact Hstk
  isplitl [Hrs]
  · iexact Hrs
  iframe Hreq Hrd Hgo Hlr Hrr Hwb Hsf Hbemu Hpc Hlrd
  iexists dd
  simp only [srvStopReqK, Bool.cond_false]
  iexact Hright

/-- **`memberBuiltL` at the run's keep mode `K`** (see the file header): its rows, the built server in `Start`'s
form `isServerBuiltC .off … (rnWalTokLM K …)` at auth off, no stop keep. -/
def memberBuiltLK (K : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (N : Nat) (served : Bool) (m : lease.Mode) (γl : GName) : IProp GF :=
  iprop(∃ (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
      (γrn : RNNames GF) (b : GoInterface) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
      (τ : SrvTr GF) (Er : RNEnv GF) (at₀ c₀ : w64) (x₀ : apply.ApplyKV),
    ⌜envAgree E E₀ ∧ E.authOn = false ∧ cfg.Logger' = lg ∧ cfg.TracerOptions' = slice.nil ∧
      cfg.WatchProgressNotifyInterval' = 0 ∧ mvcc.api.mvccLeases E.γ = γl ∧ E.authMode = AuthC.off.mode⌝ ∗
    srvServeStock s E ∗
    srvWatchBuilt s E ∗
    isServerBuiltC .off s γA ci TM E ρ ρ.rd Er γrn b (W64 0) at₀ c₀ x₀ N (rnWalTokLM K γrn (srvRAddr s)) ∗
    srvServeBuilt s E cfg ∗ srvSVRes s E ∗ srvMonitorsOff s ∗ srvMonitorRes s ∗
    srvReadyCloser s E ∗ srvNetMember γn s id τ ∗ srvTrTok γn τ ∗
    memberPeerServeRes γn τ served ∗
    srvLeaseRd s E m)

/-- `memberBuiltL` is `memberBuiltLK false`, after `isServerBuilt_offC` (an update) at the stop keep's slot. -/
theorem memberBuiltL_K (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (N : Nat) (sv : Bool) (m : lease.Mode) (γl : GName) :
    memberBuiltL (GF := GF) s ρ E₀ lg γn id N sv m γl ={⊤}=∗ memberBuiltLK false s ρ E₀ lg γn id N sv m γl := by
  iintro Hmb
  iunfold memberBuiltL at Hmb
  icases Hmb with ⟨%γA, %ci, %TM, %E, %γrn, %b, %cfg, %γk, %τ, %HE, Hstk, Hwb, Hsb, Hserve, Hsv, Hoff,
    Hlgm, Hrc, Hnm, Htokp, Hps, Hlr, Hkeep⟩
  imod isServerBuilt_offC s γA ci TM E ρ ρ.rd (srvEr ρ E₀ (W64 0) (W64 0) bootKV id (srvTrKey γn γk) (srvTrStopK γk))
    γrn b (W64 0) (W64 0) (W64 0) bootKV N $$ [Hsb Hkeep] with ⟨%hm, Hsb⟩
  · iframe Hsb
    iapply (srvStop.slot_intro s cfg E γrn γk
      (srvEr ρ E₀ (W64 0) (W64 0) bootKV id (srvTrKey γn γk) (srvTrStopK γk)) rfl) $$ Hkeep
  imodintro
  iunfold memberBuiltLK
  iexists γA, ci, TM, E, γrn, b, cfg, τ,
    (srvEr ρ E₀ (W64 0) (W64 0) bootKV id (srvTrKey γn γk) (srvTrStopK γk)), (W64 0), (W64 0), bootKV
  isplitr
  · ipureintro; exact ⟨HE.1, HE.2.1, HE.2.2.1, HE.2.2.2.1, HE.2.2.2.2.1, HE.2.2.2.2.2, hm⟩
  isplitl [Hstk]
  · iexact Hstk
  isplitl [Hwb]
  · iexact Hwb
  isplitl [Hsb]
  · simp only [rnWalTokLM, Bool.cond_false]
    iexact Hsb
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
  icases H with ⟨%γA, %ci, %TM, %E, %γrn, %b, %cfg, %τ, %Er, %at₀, %c₀, %x₀, %HE, Hstk, Hwb, Hsb, Hserve,
    Hsv, Hoff, Hmr, Hrc, #Hnm, Htokp, Hps, Hlr⟩
  ihave Hps := memberPeerServeRes_false γn τ $$ Hps
  iunfold srvReadyCloser at Hrc
  icases Hrc with ⟨Hrch, Hrc⟩
  icases srvReadyCh_recv s $$ Hrch with ⟨Hrch, #Hrr⟩
  isplitl [Hstk Hwb Hsb Hserve Hsv Hoff Hmr Hrch Hrc Htokp Hlr]
  · iunfold memberBuiltLK
    iexists γA, ci, TM, E, γrn, b, cfg, τ, Er, at₀, c₀, x₀
    isplitr
    · ipureintro; exact HE
    isplitl [Hstk]
    · iexact Hstk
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
    iexact Hlr
  · isplitr
    · iexact Hrr
    iexists τ
    isplitr
    · iexact Hnm
    iexact Hps

/-- **`memberUpL_req` at `K`**: the request view split off `memberUpLK`. -/
theorem memberUpLK_req (K : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (lm : lease.Mode) (γl : GName) :
    memberUpLK (GF := GF) K s ρ E₀ lg γn id lm γl ⊢
      memberUpLK K s ρ E₀ lg γn id lm γl ∗ ∃ (on : Bool) (E : apply.AEnv GF) (ρ' : ReqNames),
        isServerReqM on s E ρ' := by
  iintro H
  iunfold memberUpLK at H
  icases H with ⟨%E, %cfg, %γw, %HE, Hstk, Hrs, #Hreq, Hrest⟩
  isplitl [Hstk Hrs Hrest]
  · iunfold memberUpLK
    iexists E, cfg, γw
    isplitr
    · ipureintro; exact HE
    isplitl [Hstk]
    · iexact Hstk
    isplitl [Hrs]
    · iexact Hrs
    isplitr
    · iexact Hreq
    iexact Hrest
  · iexists false, E, { ρ with wait := γw }
    rw [isServerReqM_false]
    iexact Hreq

/-- **`wp_Start_builtL` at `K`**: `Start.spec` at `K`, from `memberBuiltLK K` to `memberUpLK K`. -/
theorem wp_Start_builtLK (wp_Start : EtcdServer.Start.spec (GF := GF) (hG := hG)) (K : Bool)
    (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF) (id : w64)
    (N : Nat) (sv : Bool) (HrbN : receiptBound GF ≤ N + 1) (m : lease.Mode) (γl : GName)
    (Hrb48 : receiptBound GF ≤ 2 ^ 48) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        memberBuiltLK K s ρ E₀ lg γn id N sv m γl ∗ threadTok }}
      (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Start")) (Val #()))
    {{ RET #(); memberUpLK K s ρ E₀ lg γn id m γl }} := by
  iintro %Φ ⟨#Psrv, Hmb, Htok⟩ HΦ
  iunfold memberBuiltLK at Hmb
  icases Hmb with ⟨%γA, %ci, %TM, %E, %γrn, %b, %cfg, %τ, %Er, %at₀, %c₀, %x₀, %HE, Hstk, #Hwb, Hsb, Hserve,
    Hsv, #Hoff, Hlgm, Hrc, #Hnm, Htokp, -, #Hlr⟩
  iunfold srvServeBuilt at Hserve
  icases Hserve with ⟨#Hsf, Hbemu, Hlg1, Hlg2⟩
  have h' := wp_Start K s γA ci TM .off E ρ ρ.rd Er γrn b (W64 0) at₀ c₀ x₀ N
  simp only [AuthC.isOn, isServerReqM_false, isServerReadM_false] at h'
  -- the server's member id is the member's (`srvNetMember`'s)
  icases isServerBuiltC_mid .off s γA ci TM E ρ ρ.rd Er γrn b (W64 0) at₀ c₀ x₀ N
    (rnWalTokLM K γrn (srvRAddr s)) $$ Hsb with ⟨Hsb, #HmidS, -⟩
  ihave #Hnm' := Hnm
  iunfold srvNetMember at Hnm'
  icases Hnm' with ⟨⟨%γdp, #Hpok⟩, -⟩
  iunfold srvProcOk at Hpok
  icases Hpok with ⟨%lp, %cp, %stp, %γrp, -, -, #Hmidp, -⟩
  icombine HmidS Hmidp gives %Hideq
  subst Hideq
  wp_apply h' $$ [Hsb Htok Hlg1 Hlg2 Hsv Hlgm Hrc] as ⟨%γw, #Hreq, #Hrd, -, Hgo, Hlg3, Hsr, -, %dd, Hright⟩
  · iframe; iframe #
    ipureintro; exact ⟨HE.2.2.2.2.2.2, Hrb48, HrbN, by trivial⟩
  iunfold srvStartReaders at Hsr
  icases Hsr with ⟨Hrslots, -⟩
  icases srvStartReaders_split s ρ.rd $$ Hrslots with ⟨Hrslots, Hrun⟩
  ihave Hright : ∃ (dd : GoString) (w : GName),
      srvStopRight s E ρ.rd.raft.raft ρ γrn.id dd (srvStopReqK K s E ρ dd w) $$ [Hright]
  · iexists dd, γrn.wal.stop
    iexact Hright
  iapply HΦ
  iunfold memberUpLK
  iexists E, cfg, γw
  isplitr
  · ipureintro; exact ⟨HE.1, HE.2.1, HE.2.2.1, HE.2.2.2.1, HE.2.2.2.2.1, HE.2.2.2.2.2.1⟩
  isplitl [Hstk]
  · iexact Hstk
  isplitl [Hrun]
  · iexact Hrun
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
