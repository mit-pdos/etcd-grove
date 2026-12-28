/-
**A proposal's error that is no refusal** (#101 item 6, 2026-12-22): `propFailRestIs`, the errors of
`processInternalRaftRequestOnce` other than the auth store's, whatever the auth mode, and what `togRPCError` makes of
them (`nrU_propFailRestIs`, `grpcErrOut_propFailRest`): no description in `refusalDescs`. So a refusal after an admin
request's proposal comes from the auth store's error or the apply thread's, after both of which the request's update
is given back unspent (`adminOutOn`). With `nrErrL`, "gives no refusal" at `togRPCError`'s pass-through hint, and its
lemmas (moved here from `KVAnsNR.lean`, whose auth-off form of the lemma follows).

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.KVNoRefusal
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.RefuseWhy

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3rpc

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`err` gives no refusal, unless `togRPCError` was told `L`** (persistent; I-N, the serving
path's answers; hServe kvNR, 2026-12-12): `nrErr`'s two halves, the passed-through half only where
`togRPCError` may pass `err` through (`¬ L`, `grpcErrOut`'s first arm): protobuf's marshal errors, a
put's or writing transaction's hint `L`, are never passed through, and have no description a user reads
there. -/
def nrErrL (L : Prop) (err : GoInterface) : IProp GF :=
  iprop(notAuthKey err ∗ □ (ctxPassed err -∗ ⌜¬ L⌝ -∗ ∃ m : GoString,
    go_etcd_io.etcd.cache.v3.descIs err m ∗ ⌜m ∉ nrDescs⌝))

instance nrErrL_persistent (L : Prop) (err : GoInterface) : Persistent (nrErrL (GF := GF) L err) := by
  unfold nrErrL; infer_instance

end defs

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

local macro "mem_tac" : tactic =>
  `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

local macro "p2_tac" : tactic => `(tactic| ((try unfold nrDescs go_etcd_io.etcd.cache.v3.noSpaceDesc); (try unfold kvMsgOk soloErrDescs go_etcd_io.etcd.cache.v3.noSpaceDesc authnNeverDescs go_etcd_io.etcd.cache.v3.permissionDeniedDesc go_etcd_io.etcd.cache.v3.userEmptyDesc); (try unfold go_etcd_io.etcd.cache.v3.kvRefusalDescs go_etcd_io.etcd.cache.v3.keyNotFoundDesc go_etcd_io.etcd.cache.v3.dupKeyDesc go_etcd_io.etcd.cache.v3.tooManyOpsDesc); (try unfold go_etcd_io.etcd.cache.v3.refusalDescs); decide))

/-- `nrErr` is `nrErrL` at every hint. -/
theorem nrErrL_of_nrErr (L : Prop) (err : GoInterface) : nrErr (GF := GF) err ⊢ nrErrL L err := by
  iintro #H
  iunfold nrErr at H
  icases H with ⟨#Hk, #Hd⟩
  iunfold nrErrL
  iframe Hk
  iintro !> - -
  iexact Hd

/-- `nrErrL` is monotone in its hint. -/
theorem nrErrL_mono (L L' : Prop) (h : L → L') (err : GoInterface) :
    nrErrL (GF := GF) L err ⊢ nrErrL L' err := by
  iintro #H
  iunfold nrErrL at H
  icases H with ⟨#Hk, #Hd⟩
  iunfold nrErrL
  iframe Hk
  iintro !> #Hc %hn
  iapply Hd $$ Hc %(fun hl => hn (h hl))

/-- **What `togRPCError` made of an error giving no refusal at its hint `L`** has no refusal's
description (`grpcErrOut_notDescIn`'s cases; the pass-through arm comes with `¬ L`). -/
theorem grpcErrOut_nrL (P : GoString → Prop)
    (hP : ∀ m, P m → m ∉ go_etcd_io.etcd.cache.v3.refusalDescs) (e err : GoInterface) (L : Prop)
    (hne : err ≠ GoInterface.nil) :
    grpcErrOut (GF := GF) P e err L ⊢ nrErrL L e -∗
      go_etcd_io.etcd.cache.v3.notDescIn go_etcd_io.etcd.cache.v3.refusalDescs err := by
  iintro #G #Hn
  iunfold nrErrL at Hn
  icases Hn with ⟨#Hna, #Hct⟩
  iunfold grpcErrOut at G
  icases G with ⟨%mp, %M, %kf, %kc, %ka, -, -, -, -, #HM, -, -, #Hbr⟩
  iunfold go_etcd_io.etcd.cache.v3.notDescIn
  isplitr
  · ipureintro; exact hne
  icases Hbr with (⟨%Hee, #Hcp, %HnL⟩ | %Hmap | ⟨-, %mfb, #Dfb, %Hfb⟩)
  · subst Hee
    ihave ⟨%m, #Dm, %hm⟩ := Hct $$ Hcp %HnL
    iexists m
    iframe Dm
    ipureintro; exact notRefusal_of_nr hm
  · ihave ⟨%mv, #Dv, Hr⟩ := go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrMapOk_refusal $$ HM %Hmap
    iexists mv
    iframe Dv
    icases Hr with (%Hr | ⟨%X, %HX, #Hk⟩)
    · ipureintro; exact Hr
    · iunfold notAuthKey at Hna
      ihave %Hne := Hna $$ %X %e %HX Hk
      exact absurd rfl Hne
  · iexists mfb
    iframe Dfb
    ipureintro; exact hP _ Hfb

/-- **An `etcdserver/errors` variable's error**, of a message no auth refusal variable's, no refusal's
and no KV refusal's, gives no refusal and has that message. -/
theorem nrU_errVarIs (X m : GoString) (err : GoInterface)
    (hmem : (X, m) ∈ go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs)
    (h1 : m ∉ authRefusalMsgs) (h2 : m ∉ nrDescs)
    (h3 : kvMsgOk m) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      txn.errVarIs X err -∗
      nrErr err ∗ errMsgUnlisted err (fun m => kvMsgOk m ∧
        m ∉ go_etcd_io.etcd.cache.v3.refusalDescs) ∗
        □ (⌜proto.marshalErrIs err⌝ -∗ notCtxTree err) := by
  iintro #Pa #Pe #H
  iunfold txn.errVarIs at H
  icases H with ⟨%e, #Hx, %He⟩
  rw [He]
  ihave %hM := notMarshal_of_errorsVar X m hmem _ $$ Pe Hx
  isplitl []
  · iapply nrErr_errorsVar X m _ hmem h1 h2 $$ Pa Pe Hx
  isplitl []
  · ihave Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Pe
    icases Hei with ⟨-, #Hev, -⟩
    ihave #Hnv := EtcdGrove.errorsNewVars_mem hmem $$ Hev
    iapply errMsgUnlisted_of_errMsgP
    iapply errMsgP_of_newVar _ _ _ ⟨h3, notRefusal_of_nr h2⟩ $$ Hnv Hx
  iintro !> %h; exact absurd h hM

/-- A protobuf marshal error is an interface value of another type than `*errors.errorString`. -/
theorem marshal_okTy (err : GoInterface) (h : proto.marshalErrIs err) :
    ∃ ei : GoInterfaceOk, err = GoInterface.ok ei ∧
      ei.ty ≠ go.GoType.PointerType _root_.Perennial.errors.errorString.ty := by
  rcases h with h | ⟨t, l, h, ht⟩
  · simp only [interface.mkOk] at h
    refine ⟨_, h, ?_⟩
    unfold google_golang_org.protobuf.internal.impl.errInvalidUTF8.ty
    intro h'; cases h'
  · simp only [interface.mkOk] at h
    refine ⟨_, h, ?_⟩
    intro h'; injection h' with h'; exact ht h'

/-- **A proposal's error that is not the auth store's gives no refusal** (#101 item 6, 2026-12-22), in any auth mode:
after it the client's retry interceptor sends a write no second time. `propFailRestIs`'s errors are not auth refusal
keys, have a description a user reads that is no refusal's (but at the marshal hint, where `togRPCError` passes
nothing through), and have a message no KV refusal's nor refusal's. -/
theorem nrU_propFailRestIs [_root_.Perennial.context.Assumptions] (err : GoInterface)
    (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      isPkgInit (PROP := IProp GF) pkg_id.context -∗
      propFailRestIs err -∗
      nrErrL (proto.marshalErrIs err) err ∗
        errMsgUnlisted err (fun m => kvMsgOk m ∧
          m ∉ go_etcd_io.etcd.cache.v3.refusalDescs) ∗
        □ (⌜proto.marshalErrIs err⌝ -∗ notCtxTree err) := by
  iintro #Pr #Pa #Pe #Pc #H
  iunfold propFailRestIs at H
  icases H with (#H | #H | #H | #H | #H | #H)
  · ihave ⟨#Hn, #Hu, #Hh⟩ := nrU_errVarIs _ go!"etcdserver: too many requests" err
      (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac)
      (by unfold authRefusalMsgs; decide) (by p2_tac) (by p2_tac) $$ Pa Pe H
    iframe Hu Hh; iapply nrErrL_of_nrErr $$ Hn
  · iunfold marshalErrIs at H
    icases H with ⟨-, #Hnc, %hM, #HmP⟩
    obtain ⟨ei, rfl, hty⟩ := marshal_okTy err hM
    isplitl []
    · iunfold nrErrL
      isplitl []
      · iapply notAuthKey_of_ty ei hty $$ Pa
      iintro !> - %hn
      exact absurd hM hn
    isplitl []; rotate_left
    · iintro !> -; iexact Hnc
    iapply errMsgUnlisted_of_errMsgP
    iapply errMsgP_mono _ _ _ ?_ $$ HmP
    intro m hm
    rcases hm with rfl | ⟨s, rfl⟩
    · exact ⟨by p2_tac, by p2_tac⟩
    · exact ⟨kvMsgOk_of_prefix _ _ (by p2_tac), notMem_of_prefix _ _ _ (by p2_tac)⟩
  · ihave ⟨#Hn, #Hu, #Hh⟩ := nrU_errVarIs _ go!"etcdserver: request is too large" err
      (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac)
      (by unfold authRefusalMsgs; decide) (by p2_tac) (by p2_tac) $$ Pa Pe H
    iframe Hu Hh; iapply nrErrL_of_nrErr $$ Hn
  · iunfold raftPropErrIs at H
    icases H with (%Hn | #Hs | #Hd | #Hc)
    · exact absurd Hn hne
    · ihave ⟨#CS, -⟩ := raftPropErrCells $$ Pr
      isplitl []
      · iapply nrErrL_of_nrErr
        iapply nrErr_of_errVarCell _ _ err (by unfold authRefusalMsgs; decide) (by p2_tac) $$ Pa CS Hs
      ihave %hM := notMarshal_of_cell _ _ _ $$ CS Hs
      isplitl []; rotate_left
      · iintro !> %h; exact absurd h hM
      ihave #Hnv := errorsNewVar_of_errVarCell _ _ $$ CS
      iapply errMsgUnlisted_of_errMsgP
      iapply errMsgP_of_newVar _ _ _ ⟨by p2_tac, by p2_tac⟩ $$ Hnv Hs
    · ihave ⟨-, #CD⟩ := raftPropErrCells $$ Pr
      isplitl []
      · iapply nrErrL_of_nrErr
        iapply nrErr_of_errVarCell _ _ err (by unfold authRefusalMsgs; decide) (by p2_tac) $$ Pa CD Hd
      ihave %hM := notMarshal_of_cell _ _ _ $$ CD Hd
      isplitl []; rotate_left
      · iintro !> %h; exact absurd h hM
      ihave #Hnv := errorsNewVar_of_errVarCell _ _ $$ CD
      iapply errMsgUnlisted_of_errMsgP
      iapply errMsgP_of_newVar _ _ _ ⟨by p2_tac, by p2_tac⟩ $$ Hnv Hd
    · isplitl []
      · iapply nrErrL_of_nrErr
        ihave #Hc' := Hc
        iunfold context.isCtxErr at Hc'
        icases Hc' with (⟨#HcV, -⟩ | ⟨#HdV, -⟩)
        · iapply nrErr_ctxVar err $$ Pc Pa [HcV]; ileft; iexact HcV
        · iapply nrErr_ctxVar err $$ Pc Pa [HdV]; iright; iexact HdV
      ihave %hM := notMarshal_of_isCtxErr _ $$ Hc
      isplitl []; rotate_left
      · iintro !> %h; exact absurd h hM
      iapply errMsgUnlisted_of_errMsgP
      iapply errMsgP_of_isCtxErr _ ⟨⟨by p2_tac, by p2_tac⟩, ⟨by p2_tac, by p2_tac⟩⟩ $$ Hc
  · iunfold ctxPropErrIs at H
    icases H with (#H | #H | #H | #H)
    · ihave ⟨#Hn, #Hu, #Hh⟩ := nrU_errVarIs _ go!"etcdserver: request cancelled" err
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac)
        (by unfold authRefusalMsgs; decide) (by p2_tac) (by p2_tac) $$ Pa Pe H
      iframe Hu Hh; iapply nrErrL_of_nrErr $$ Hn
    · ihave ⟨#Hn, #Hu, #Hh⟩ := nrU_errVarIs _ go!"etcdserver: request timed out" err
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac)
        (by unfold authRefusalMsgs; decide) (by p2_tac) (by p2_tac) $$ Pa Pe H
      iframe Hu Hh; iapply nrErrL_of_nrErr $$ Hn
    · ihave ⟨#Hn, #Hu, #Hh⟩ := nrU_errVarIs _
        go!"etcdserver: request timed out, possibly due to previous leader failure" err
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac)
        (by unfold authRefusalMsgs; decide) (by p2_tac) (by p2_tac) $$ Pa Pe H
      iframe Hu Hh; iapply nrErrL_of_nrErr $$ Hn
    · ihave ⟨#Hn, #Hu, #Hh⟩ := nrU_errVarIs _
        go!"etcdserver: request timed out, possibly due to connection lost" err
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac)
        (by unfold authRefusalMsgs; decide) (by p2_tac) (by p2_tac) $$ Pa Pe H
      iframe Hu Hh; iapply nrErrL_of_nrErr $$ Hn
  · ihave ⟨#Hn, #Hu, #Hh⟩ := nrU_errVarIs _ go!"etcdserver: server stopped" err
      (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac)
      (by unfold authRefusalMsgs; decide) (by p2_tac) (by p2_tac) $$ Pa Pe H
    iframe Hu Hh; iapply nrErrL_of_nrErr $$ Hn

/-- **What `togRPCError` makes of such an error is no refusal** (`nrU_propFailRestIs`, `grpcErrOut_nrL`), at the
message property and the hint that lemma gives. -/
theorem grpcErrOut_propFailRest [_root_.Perennial.context.Assumptions] (e0 e : GoInterface)
    (h0 : e0 ≠ GoInterface.nil) (hne : e ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      isPkgInit (PROP := IProp GF) pkg_id.context -∗
      propFailRestIs e0 -∗
      grpcErrOut (fun m => kvMsgOk m ∧
        m ∉ go_etcd_io.etcd.cache.v3.refusalDescs) e0 e (proto.marshalErrIs e0) -∗
      go_etcd_io.etcd.cache.v3.notDescIn go_etcd_io.etcd.cache.v3.refusalDescs e := by
  iintro #Pr #Pa #Pe #Pc #H #G
  ihave ⟨#Hn, -, -⟩ := nrU_propFailRestIs e0 h0 $$ Pr Pa Pe Pc H
  iapply (grpcErrOut_nrL _ (fun _ h => h.2) e0 e _ hne) $$ G Hn

end proofs

end v3rpc
end EtcdGrove
end Perennial
