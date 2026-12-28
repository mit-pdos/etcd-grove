/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__claimLeasePrimary.lean` (lease timing S5
stage B, #90, 2026-12-06; the first slice, safety): a `context.WithTimeout` child of `s.ctx`
(`srvLeadCheckOk`), the deferred `cancel`, the member id, the request's allocation, then `raftRequest`,
the claim proposed through `reqPropOk`'s lease-primary form with auth off and `reqPropOkOn`'s non-write
form with auth on (`primaryPropOk`, ledger 2026-12-07), and its error logged. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__claimLeasePrimary
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MemberID
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__ReqTimeout
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__raftRequest
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Warn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ModeSpecs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ProposerLemmas
public import Proof.context.LibKeysChain
public import Proof.context.ReqKeys
public import Proof.go_etcd_io.etcd.server.v3.auth.InvAuth
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryOps

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

set_option maxHeartbeats 2000000 in
theorem EtcdServer.claimLeasePrimary.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hReqT : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG))
    (hM : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hRR : EtcdServer.raftRequest.spec (GF := GF) (hG := hG))
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG)) :
    EtcdServer.claimLeasePrimary.spec (GF := GF) (hG := hG) := by
  intro s E ρ γr id
  wp_start as ⟨#Hq, #Hr, #Hid, #Hseen, Hltr, HRD, #Hidc, Hlgr⟩
  ihave ⟨%et, %tm, #Het, #Htm⟩ := isServerReqM_cfgTicks _ _ _ _ $$ Hq
  ihave #Hr' := Hr
  iunfold isServerReadM at Hr'
  icases Hr' with ⟨%v, #Hw⟩
  iunfold srvReadFieldsAtM at Hw
  icases Hw with ⟨-, -, -, -, -, -, -, -, -, #Hlgf, #Hlgok, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hlck, -⟩
  iunfold srvLeadCheckOk at Hlck
  icases Hlck with ⟨-, -, ⟨%ctx, %cd, #Hctxf, #Hctxi, #Hcbg⟩⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply hReqT (structFieldRef EtcdServer go!"Cfg" s) et tm as %tmo -
  · iframe #
  (try wp_auto)
  wp_apply context.wp_WithTimeout ctx cd tmo $$ [] as %cctx %γc %cancel %dl ⟨#Hcancel, #Hcctx, #Hcf⟩
  · iframe #
  ihave #Hcbg' := ctxValueFrom_trans' _ _ _ $$ [Hcbg Hcf]
  · iframe Hcbg Hcf
  ihave #Hlib := context.libCtxOk_bgFrom cctx $$ [Pctx Hcbg']
  · iframe Pctx Hcbg'
  ihave #Hspan := spanCtxOk_bgFrom' cctx $$ [Pctx Hcbg']
  · iframe Pctx Hcbg'
  ihave #Hst := startTimeOk_of_bgFrom cctx $$ [Pctx Hcbg']
  · iframe Pctx Hcbg'
  ihave ⟨%tok, #Htk⟩ := auth.ctxToken_of_libCtxOk cctx $$ Hlib
  ihave #HtokR : □ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok cctx) tok) $$ []
  · iintro !> -; iexact Htk
  (try wp_auto)
  wp_apply (hM s id) $$ []
  · iframe #
  (try wp_auto)
  -- `&pb.InternalRaftRequest{LeasePrimary: &pb.LeasePrimaryRequest{MemberId: id}}`, read-only but for
  -- its header
  imod EtcdPb.leasePrimaryReq_freeze_lit _ _ ⊤ $$ [«$v0»] with #HrF
  · iframe «$v0»; ipureintro; rfl
  let rq : apply.IRRModel := { apply.irrEmpty with leasePrimary := some id }
  have Hk : apply.dispatchKind rq = .leasePrimary := by
    simp [rq, apply.dispatchKind, apply.irrEmpty]
  ihave #Hstamp : primaryStamp ρ.raft.raft.cl rq $$ []
  · unfold primaryStamp
    rw [if_pos Hk, show rq.leasePrimary = some id from rfl]
    dsimp only
    split
    · itrivial
    · next hn => iapply Hseen; ipureintro; exact hn
  have hprim : primaryPropOk rq :=
    ⟨Hk, by simp [rq, apply.needAdminPermission, apply.irrEmpty],
      by simp [rq, apply.noSideEffect, apply.irrEmpty]⟩
  have Hshape : ∀ lm, rqShape lm rq := fun lm =>
    ⟨fun on => ⟨by rw [Hk]; decide, by rw [Hk]; intro h; cases h⟩,
      fun log _ => by unfold apply.rqOk; rw [Hk]; exact hprim⟩
  ihave Hirr := irrReqOwn_lit «$a1_ptr» { EtcdPb.irrEmpty with leasePrimary := some ⟨id, []⟩ } _ rq
    (irrRepr_of_none rfl rfl rfl rfl rfl rfl) rfl (by
      have hv : varintSize (uint.nat id) ≤ 9 + 1 :=
        varintSize_le_of_lt128 9 _ (Nat.lt_of_lt_of_le (BitVec.isLt id) (by decide))
      irr_size (show EtcdPb.leasePrimaryReqSize ⟨id, []⟩ < 2 ^ 10 by
        unfold EtcdPb.leasePrimaryReqSize EtcdPb.varSize; simp only [List.length_nil]; split <;> omega)) $$ [«$a1»]
  · iframe «$a1»
    isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
    simp only [EtcdPb.irrOptsRo, EtcdPb.irrEmpty, EtcdPb.optRo]
    repeat (isplitr; · first | (ipureintro; trivial) | (iExactEq HrF; rfl))
    first | (ipureintro; trivial) | (iExactEq HrF; rfl)
  imod monoListLbOwn_nil (GF := GF) E.γs.slog with #HF0
  ihave #HF : srvApi.kvLogLb E.γs [] $$ []
  · iunfold srvApi.kvLogLb; iexact HF0
  imod Hidc with Hc
  -- `s.raftRequest(ctx, …)`: the claim, no KV effect, its result trivial
  wp_apply hRR s E ρ cctx { cd with Deadline := some dl, PDone := iprop(True), Done_gn := γc } tok «$a1_ptr» rq
      (fun _ _ => iprop(True)) iprop(True) [] rfl (apply.irrDepthOk_of_txnW_none rfl) $$ [Hltr HRD Hc Hirr]
    as %resp %err ⟨Hltr, HRD, -⟩
  · iframe # Hltr HRD Hc
    isplitl [Hirr]
    · iexact Hirr
    · isplit
      · itrivial
      iapply reqPropOkMC_intro
      cases hon : ρ.kv.au
      · iunfold reqPropOkM
        try dsimp only
        iframe Hstamp
        isplitl
        rotate_left
        · ipureintro; exact attrIdOk_of_kind _ rq (by rw [Hk]; intro hk; cases hk)
        iexists (fun _ => iprop(True))
        isplitl
        · iunfold reqPropOk
          iright; iright; iright; ileft
          ipureintro; exact ⟨hprim, Hshape _, rfl⟩
        ipureintro; rfl
      · iunfold reqPropOkM
        try dsimp only
        iframe Hstamp
        isplitl
        rotate_left
        · ipureintro; exact attrIdOk_of_kind _ rq (by rw [Hk]; intro hk; cases hk)
        iintro %hm
        iunfold reqPropOkOn
        ileft
        isplitr
        · ipureintro
          exact ⟨Or.inr (Or.inl hprim), primaryPropOk_nonwrite _ hprim, Hshape .none, rfl⟩
        · unfold disarmPropOk
          ileft; ipureintro
          intro hd
          have h := hprim.1
          rw [show apply.dispatchKind rq = .alarm from hd.1] at h
          cases h
  (try wp_auto)
  by_cases he : err = GoInterface.nil
  · subst he
    (try wp_auto)
    wp_apply Hcancel
    (try wp_auto)
    (try imodintro)
    (try wp_auto)
    iapply HΦ
    iframe Hltr HRD Hlgr
  · -- `s.Logger().Warn("failed to claim the lessor's primacy", zap.Error(err))`
    obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
      cases err with
      | nil => exact absurd rfl he
      | ok ei => exact ⟨ei, rfl⟩
    (try wp_auto)
    wp_apply hZE as %f1 -
    (try wp_auto)
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl ⟨-, -⟩
    (try wp_auto)
    wp_apply hLg s _ $$ [Hlgr] as ⟨-, Hlgr⟩
    · iframe #; iframe Hlgr
    (try wp_auto)
    wp_apply hWarn _ $$ []
    · iframe #
    (try wp_auto)
    wp_apply Hcancel
    (try wp_auto)
    (try imodintro)
    (try wp_auto)
    iapply HΦ
    iframe Hltr HRD Hlgr

end proof

end EtcdGrove
end Perennial
