/-
**Where the no-space text cannot come from** (#89, 2026-12-24): the errors of the KV handlers that never answer
`etcdserver: mvcc: database space exceeded` (`noSpaceDesc`), `Range`, `DeleteRange` and `Compact`. The text is
`togRPCError`'s for `errors.ErrNoSpace` alone (`grpcErrMapAuthOk`'s no-space clause; no server error has it as its own
text, `nrDescs`), and none of these three handlers' server errors is `ErrNoSpace` (`NoSpaceErr.lean`; a read's, here).

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.KVAnsNR
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NoSpaceErr

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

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
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

local macro "mem_tac" : tactic =>
  `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

/-- No check's error is the no-space one. -/
theorem checkErr_desc_ne_noSpace (e : CheckErr) : e.desc ≠ go_etcd_io.etcd.cache.v3.noSpaceDesc := by
  cases e <;> decide

/-- **A check's error is not the no-space one** (`checkOut`: an `rpctypes` variable's error). -/
theorem checkOut_ne_noSpace (e : CheckErr) (resp : Loc) (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes ⊢
      checkOut e resp err -∗
      ∃ m : GoString, go_etcd_io.etcd.cache.v3.descIs err m ∗ ⌜m ≠ go_etcd_io.etcd.cache.v3.noSpaceDesc⌝ := by
  iintro #Pr Hc
  iunfold checkOut at Hc
  icases Hc with ⟨-, #Hv⟩
  ihave #Hd := checkErr_descIs e err $$ Pr Hv
  iexists e.desc
  iframe Hd
  ipureintro; exact checkErr_desc_ne_noSpace e

/-- **What `togRPCError` makes of a server error** that gives no refusal at its hint `L` (`nrErrL`) has not the no-space
description, unless the error is `ErrNoSpace`: passed through, its own (`nrDescs`); mapped, only `ErrNoSpace`'s has it;
otherwise its message (`P`). -/
theorem grpcErrOut_ne_noSpace (P : GoString → Prop)
    (hP : ∀ m, P m → m ≠ go_etcd_io.etcd.cache.v3.noSpaceDesc) (e err : GoInterface) (L : Prop)
    (hne : e ≠ GoInterface.nil) :
    grpcErrOut (GF := GF) P e err L ⊢ nrErrL L e -∗
      (∃ m : GoString, go_etcd_io.etcd.cache.v3.descIs err m ∗ ⌜m ≠ go_etcd_io.etcd.cache.v3.noSpaceDesc⌝) ∨
        noSpaceErr e := by
  iintro #G #Hn
  iunfold nrErrL at Hn
  icases Hn with ⟨-, #Hct⟩
  iunfold grpcErrOut at G
  icases G with ⟨%mp, %M, %kf, %kc, %ka, -, -, -, -, -, -, #HMA, #Hbr⟩
  icases Hbr with (⟨%Hee, #Hcp, %HnL⟩ | %Hmap | ⟨-, %mfb, #Dfb, %Hfb⟩)
  · subst Hee
    ihave ⟨%m, #Dm, %hm⟩ := Hct $$ Hcp %HnL
    ileft
    iexists m
    iframe Dm
    ipureintro; exact ne_noSpace_of_nr hm
  · ihave ⟨%mv, #Dv, #Hr⟩ := go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrMapAuthOk_valNoSpace $$ HMA %Hmap
    by_cases hm : mv = go_etcd_io.etcd.cache.v3.noSpaceDesc
    · ihave #Hk := Hr $$ %hm
      iright
      iunfold noSpaceErr, txn.errVarIs
      cases e with
      | nil => exact absurd rfl hne
      | ok ei =>
        iexists ei
        iframe Hk
        ipureintro; rfl
    · ileft
      iexists mv
      iframe Dv
      ipureintro; exact hm
  · ileft
    iexists mfb
    iframe Dfb
    ipureintro; exact hP _ Hfb

/-- mvcc's two read errors are not `ErrNoSpace`. -/
theorem mvccVar_noSpaceErr (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      ((globalAddr go_etcd_io.etcd.server.v3.storage.mvcc.ErrFutureRev ↦□ e : IProp GF) ∨
        (globalAddr go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted ↦□ e : IProp GF)) -∗
      noSpaceErr e -∗ False := by
  iintro #Pm #Pe #He #Hn
  ihave Hm : (go_etcd_io.etcd.server.v3.storage.mvcc.mvccInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pm
  icases Hm with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, #CC, #CF, -⟩
  icases He with (#He | #He)
  · iapply errVarCell_noSpaceErr _ _ e (by decide) $$ Pe CF He Hn
  · iapply errVarCell_noSpaceErr _ _ e (by decide) $$ Pe CC He Hn

/-- The read index's errors are not `ErrNoSpace`. -/
theorem readErrIs_noSpaceErr (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ⊢
      readErrIs e -∗ noSpaceErr e -∗ False := by
  iintro #Pe #H #Hn
  ihave #Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pe
  icases Hei with ⟨-, -, #Hcells⟩
  iunfold readErrIs at H
  icases H with (%Hnil | #Hc | #Hs | #Hl | #Ht)
  · ihave %h := noSpaceErr_ne_nil e $$ Hn
    exact absurd Hnil h
  · ihave ⟨%x, %Hx, #Hcell⟩ := noSpaceErr_cell e $$ Pe Hn
    iunfold context.isCtxErr at Hc
    icases Hc with (⟨-, %y, %hy, #Hs⟩ | ⟨-, %hv⟩)
    · rw [Hx] at hy
      injection hy with hy
      injection hy with _ Hv
      have hxy : x = y := go.intoVal_inj (V := Loc) Hv
      subst hxy
      iunfold EtcdGrove.errStrCell at Hcell
      icombine Hcell Hs gives %Hmm
      exact absurd Hmm (by decide)
    · rw [Hx] at hv
      injection hv with hv
      injection hv with hty
      simp [context.deadlineExceededError.ty] at hty
  · ihave #CX := EtcdGrove.errVarCells_mem (l := go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs)
      (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrStopped) (m := go!"etcdserver: server stopped")
      (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) $$ Hcells
    iapply errVarCell_noSpaceErr _ _ e (by decide) $$ Pe CX Hs Hn
  · ihave #CX := EtcdGrove.errVarCells_mem (l := go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs)
      (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrLeaderChanged) (m := go!"etcdserver: leader changed")
      (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) $$ Hcells
    iapply errVarCell_noSpaceErr _ _ e (by decide) $$ Pe CX Hl Hn
  · ihave #CX := EtcdGrove.errVarCells_mem (l := go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs)
      (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTimeout) (m := go!"etcdserver: request timed out")
      (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; mem_tac) $$ Hcells
    iapply errVarCell_noSpaceErr _ _ e (by decide) $$ Pe CX Ht Hn

/-- `rangeKeys`' wrap of a context error is not `ErrNoSpace`. -/
theorem rangeKeysErr_noSpaceErr (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ⊢
      mvcc.rangeKeysErr e -∗ noSpaceErr e -∗ False := by
  iintro #Pe #Hk #Hn
  ihave ⟨%xk, %Hx, #CKc⟩ := noSpaceErr_cell e $$ Pe Hn
  iunfold mvcc.rangeKeysErr at Hk
  icases Hk with ⟨-, ⟨%ii, %inner, %Hii, #Hw, -⟩, -⟩
  rw [Hii] at Hx
  iunfold EtcdGrove.fmt.errorfWrapIs at Hw
  icases Hw with (#HM | #HW)
  · iunfold EtcdGrove.fmt.modelErrIs at HM
    icases HM with ⟨%y, %Hy, %s, #Hc, -⟩
    subst Hy
    ihave %Hyk := EtcdGrove.errStrCell_ne y xk _ _
      (fun h => absurd (congrArg List.head? h) (by simp)) $$ Hc CKc
    exfalso
    apply Hyk; injection Hx with h; injection h with _ hv
    exact go.intoVal_inj (V := Loc) hv
  iunfold EtcdGrove.fmt.wrapErrIs at HW
  icases HW with ⟨%Hm, -, -⟩
  exfalso
  simp only [interface.mkOk] at Hx; injection Hx with h; subst h
  exact absurd Hm.2.1 (EtcdGrove.ErrorStringLeaf.leaf #xk).2.1

/-- **A `Range` is never answered `ErrNoSpace`** (`rangeErrOut`: it is not proposed, so no applier refuses it). -/
theorem rangeErrOut_noSpaceErr (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (F : mvcc.Log) (o : OpFull)
    (Q : List EntryModel → IProp GF) (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      rangeErrOut E γr c F o Q e -∗ noSpaceErr e -∗ False := by
  iintro #Pm #Pa #Pe #H #Hn
  iunfold rangeErrOut at H
  icases H with (⟨%ef, #Hf, %He, -⟩ | ⟨%ec, #Hc, %He, -⟩ | #Ha | #Hr | #Hk)
  · subst He
    iapply mvccVar_noSpaceErr _ $$ Pm Pe [Hf] Hn
    ileft; iexact Hf
  · subst He
    iapply mvccVar_noSpaceErr _ $$ Pm Pe [Hc] Hn
    iright; iexact Hc
  · iapply authErrVarIs_noSpaceErr e $$ Pa Pe Ha Hn
  · iapply readErrIs_noSpaceErr e $$ Pe Hr Hn
  · iapply rangeKeysErr_noSpaceErr e $$ Pe Hk Hn

/-- **The error of a failed `Range` has not the no-space description**: its description's facts (`permDescOf`) with it
say the error was `ErrNoSpace`. -/
theorem permDescOf_ne_noSpace (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (F : mvcc.Log) (o : OpFull)
    (Q : List EntryModel → IProp GF) (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      rangeErrOut E γr c F o Q e -∗
      □ ∀ m : GoString, permDescOf e m -∗ ⌜m ≠ go_etcd_io.etcd.cache.v3.noSpaceDesc⌝ := by
  iintro #Pm #Pa #Pe #H !> %m #Hd
  by_cases hm : m = go_etcd_io.etcd.cache.v3.noSpaceDesc
  · iunfold permDescOf at Hd
    icases Hd with ⟨-, -, #Hd⟩
    ihave #Hn := Hd $$ %hm
    iexfalso
    iapply rangeErrOut_noSpaceErr E γr c F o Q e $$ Pm Pa Pe H Hn
  · ipureintro; exact hm

/-- **A `DeleteRange` is never answered `ErrNoSpace`** (`deleteErr`: the apply's or the proposal's). -/
theorem deleteErr_noSpace (E : apply.AEnv GF) (ρ : ReqNames) (F : mvcc.Log) (o : OpFull) (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply -∗
      deleteErr E ρ F o e -∗ noSpaceErr e -∗ False := by
  iintro #Pr #Pa #Pe #Pap H #Hn
  iunfold deleteErr at H
  icases H with (⟨%hm, %rq', %hrq, H⟩ | ⟨#H, -⟩)
  · subst hrq
    iapply deleteErr_noSpaceErr E o hm F e $$ Pa Pe Pap H Hn
  · iapply propFailIs_noSpaceErr _ e $$ Pr Pa Pe H Hn

end proofs

end v3rpc
end EtcdGrove
end Perennial
