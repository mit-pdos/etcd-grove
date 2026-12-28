/-
**A failed compaction's error has no refusal's description** (hServe G4′, 2026-12-12, ledger of that
date): what `togRPCError`'s spec asks of its argument for `kvServer.Compact`'s server arm, from G4's
`cmpErrIs M err` at any auth mode `M` (`cmpErrIs_unlisted`): if `err` is no key of the error map, its
message is none of `kvRefusalDescs` and `refusalDescs` (`errMsgUnlisted`), and a marshal error is no
context error (`notCtxTree`). Mode-free: the auth store's errors have messages `"auth: ..."`, in
neither list. Defs-tier, so that the proof of `kvServer.Compact` imports it and not `KVAnsNR`.

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.KVNoRefusal

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3rpc

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [v3_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

local macro "mem_tac" : tactic =>
  `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

local macro "p2_tac" : tactic => `(tactic| ((try unfold kvMsgOk soloErrDescs go_etcd_io.etcd.cache.v3.noSpaceDesc authnNeverDescs go_etcd_io.etcd.cache.v3.permissionDeniedDesc go_etcd_io.etcd.cache.v3.userEmptyDesc); (try unfold go_etcd_io.etcd.cache.v3.kvRefusalDescs go_etcd_io.etcd.cache.v3.keyNotFoundDesc go_etcd_io.etcd.cache.v3.dupKeyDesc go_etcd_io.etcd.cache.v3.tooManyOpsDesc); (try unfold go_etcd_io.etcd.cache.v3.refusalDescs); decide))

/-- **An auth variable's `Error()`** returns a message of `auth.authErrTexts` (its cell). -/
theorem errMsgP_of_authErrVarIsP (P : GoString → Prop)
    (hP : ∀ m ∈ go_etcd_io.etcd.server.v3.auth.authErrTexts, P m) (err : GoInterface)
    (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      authErrVarIs err -∗ errMsgP err P := by
  iintro #Pa #Hau
  iunfold authErrVarIs at Hau
  icases Hau with (%Hn | ⟨%g, %e, %Hg, #Hge, %He⟩)
  · exact absurd Hn hne
  subst He
  obtain ⟨⟨g', m⟩, hmem, rfl⟩ := List.mem_map.1 (authErrVarNames_sub Hg.1)
  ihave Ha : (go_etcd_io.etcd.server.v3.auth.authInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pa
  icases Ha with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HAC, -⟩
  ihave #Hcell := EtcdGrove.errVarCells_mem hmem $$ HAC
  ihave #Hnv := errorsNewVar_of_errVarCell _ _ $$ Hcell
  have ht : m ∈ go_etcd_io.etcd.server.v3.auth.authErrTexts := by
    rw [← go_etcd_io.etcd.server.v3.auth.authErrMsgs_snd]
    exact List.mem_map_of_mem (f := Prod.snd) hmem
  iapply errMsgP_of_newVar _ _ _ (hP m ht) $$ Hnv Hge

/-- **An `etcdserver/errors` variable's message is unlisted** (no KV refusal's, no refusal's), and the
variable is no marshal error. -/
theorem unl_errVarIs (X m : GoString) (err : GoInterface)
    (hmem : (X, m) ∈ go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs)
    (h2 : m ∉ go_etcd_io.etcd.cache.v3.refusalDescs)
    (h3 : kvMsgOk m) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ⊢
      txn.errVarIs X err -∗
      errMsgUnlisted err (fun m => kvMsgOk m ∧
        m ∉ go_etcd_io.etcd.cache.v3.refusalDescs) ∗
        □ (⌜proto.marshalErrIs err⌝ -∗ notCtxTree err) := by
  iintro #Pe #H
  iunfold txn.errVarIs at H
  icases H with ⟨%e, #Hx, %He⟩
  rw [He]
  ihave %hM := notMarshal_of_errorsVar X m hmem _ $$ Pe Hx
  isplitl []
  · ihave Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Pe
    icases Hei with ⟨-, #Hev, -⟩
    ihave #Hnv := EtcdGrove.errorsNewVars_mem hmem $$ Hev
    iapply errMsgUnlisted_of_errMsgP
    iapply errMsgP_of_newVar _ _ _ ⟨h3, h2⟩ $$ Hnv Hx
  iintro !> %h; exact absurd h hM

/-- **A proposal's failure, in any auth mode** (`propFailIs M`), has an unlisted message and is a
marshal error only with `notCtxTree`: `nrU_propFailIs_off`'s message halves, its auth arm (refuted
there by the off view) by the auth texts' prefix `"auth: "`. -/
theorem propFailIs_unlisted (M : auth.AuthMode) (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      propFailIs M err -∗
      errMsgUnlisted err (fun m => kvMsgOk m ∧
          m ∉ go_etcd_io.etcd.cache.v3.refusalDescs) ∗
        □ (⌜proto.marshalErrIs err⌝ -∗ notCtxTree err) := by
  iintro #Pr #Pa #Pe #H
  iunfold propFailIs at H
  icases H with (#H | ⟨#Hau, -⟩ | #H | #H | #H | #H | #H)
  · iapply unl_errVarIs _ go!"etcdserver: too many requests" err
      (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac)
      (by p2_tac) (by p2_tac) $$ Pe H
  · ihave %hM := notMarshal_of_authErrVarIs err $$ Pa Hau
    isplitl []
    · iapply errMsgUnlisted_of_errMsgP
      iapply errMsgP_of_authErrVarIsP _
        (by unfold go_etcd_io.etcd.server.v3.auth.authErrTexts; p2_tac) err hne $$ Pa Hau
    iintro !> %h; exact absurd h hM
  · iunfold marshalErrIs at H
    icases H with ⟨-, #Hnc, %hM, #HmP⟩
    isplitl []; rotate_left
    · iintro !> -; iexact Hnc
    iapply errMsgUnlisted_of_errMsgP
    iapply errMsgP_mono _ _ _ ?_ $$ HmP
    intro m hm
    rcases hm with rfl | ⟨s, rfl⟩
    · exact ⟨by p2_tac, by p2_tac⟩
    · exact ⟨kvMsgOk_of_prefix _ _ (by p2_tac), notMem_of_prefix _ _ _ (by p2_tac)⟩
  · iapply unl_errVarIs _ go!"etcdserver: request is too large" err
      (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac)
      (by p2_tac) (by p2_tac) $$ Pe H
  · iunfold raftPropErrIs at H
    icases H with (%Hn | #Hs | #Hd | #Hc)
    · exact absurd Hn hne
    · ihave ⟨#CS, -⟩ := raftPropErrCells $$ Pr
      ihave %hM := notMarshal_of_cell _ _ _ $$ CS Hs
      isplitl []; rotate_left
      · iintro !> %h; exact absurd h hM
      ihave #Hnv := errorsNewVar_of_errVarCell _ _ $$ CS
      iapply errMsgUnlisted_of_errMsgP
      iapply errMsgP_of_newVar _ _ _ ⟨by p2_tac, by p2_tac⟩ $$ Hnv Hs
    · ihave ⟨-, #CD⟩ := raftPropErrCells $$ Pr
      ihave %hM := notMarshal_of_cell _ _ _ $$ CD Hd
      isplitl []; rotate_left
      · iintro !> %h; exact absurd h hM
      ihave #Hnv := errorsNewVar_of_errVarCell _ _ $$ CD
      iapply errMsgUnlisted_of_errMsgP
      iapply errMsgP_of_newVar _ _ _ ⟨by p2_tac, by p2_tac⟩ $$ Hnv Hd
    · ihave %hM := notMarshal_of_isCtxErr _ $$ Hc
      isplitl []; rotate_left
      · iintro !> %h; exact absurd h hM
      iapply errMsgUnlisted_of_errMsgP
      iapply errMsgP_of_isCtxErr _ ⟨⟨by p2_tac, by p2_tac⟩, ⟨by p2_tac, by p2_tac⟩⟩ $$ Hc
  · iunfold ctxPropErrIs at H
    icases H with (#H | #H | #H | #H)
    · iapply unl_errVarIs _ go!"etcdserver: request cancelled" err
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac)
        (by p2_tac) (by p2_tac) $$ Pe H
    · iapply unl_errVarIs _ go!"etcdserver: request timed out" err
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac)
        (by p2_tac) (by p2_tac) $$ Pe H
    · iapply unl_errVarIs _
        go!"etcdserver: request timed out, possibly due to previous leader failure" err
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac)
        (by p2_tac) (by p2_tac) $$ Pe H
    · iapply unl_errVarIs _
        go!"etcdserver: request timed out, possibly due to connection lost" err
        (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac)
        (by p2_tac) (by p2_tac) $$ Pe H
  · iapply unl_errVarIs _ go!"etcdserver: server stopped" err
      (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac)
      (by p2_tac) (by p2_tac) $$ Pe H

/-- **A failed compaction's error, in any auth mode** (`cmpErrIs M`), has an unlisted message and is a
marshal error only with `notCtxTree` (`togRPCError.spec`'s premises at `kvServer.Compact`'s server arm;
G4′): the proposal's (`propFailIs_unlisted`), mvcc's two (map keys), `ErrCorrupt` (`unl_errVarIs`). -/
theorem cmpErrIs_unlisted (M : auth.AuthMode) (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc -∗
      cmpErrIs M err -∗
      errMsgUnlisted err (fun m => kvMsgOk m ∧
          m ∉ go_etcd_io.etcd.cache.v3.refusalDescs) ∗
        □ (⌜proto.marshalErrIs err⌝ -∗ notCtxTree err) := by
  iintro #Pr #Pa #Pe #Pm #H
  iunfold cmpErrIs at H
  icases H with (#H | #H | #H | #H)
  · iapply propFailIs_unlisted M err hne $$ Pr Pa Pe H
  · iunfold txn.errVarIs at H
    icases H with ⟨%e, #Hx, %He⟩
    rw [He]
    ihave %hM := notMarshal_of_mvccReadErr _ $$ Pm [Hx]
    · iright; iexact Hx
    isplitl []
    · iapply errMsgUnlisted_of_listed go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted _ _
        (by simp [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrKeyGlobals]) $$ Hx
    iintro !> %h; exact absurd h hM
  · iunfold txn.errVarIs at H
    icases H with ⟨%e, #Hx, %He⟩
    rw [He]
    ihave %hM := notMarshal_of_mvccReadErr _ $$ Pm [Hx]
    · ileft; iexact Hx
    isplitl []
    · iapply errMsgUnlisted_of_listed go_etcd_io.etcd.server.v3.storage.mvcc.ErrFutureRev _ _
        (by simp [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrKeyGlobals]) $$ Hx
    iintro !> %h; exact absurd h hM
  · iapply unl_errVarIs _ go!"etcdserver: corrupt cluster" err
      (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac)
      (by p2_tac) (by p2_tac) $$ Pe H

end proofs

end v3rpc
end EtcdGrove
end Perennial
