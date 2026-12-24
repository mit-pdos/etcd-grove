/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.togRPCError
public import Spec.errors.Is
public import Spec.errors.IsDeadlineExceeded
public import Spec.google_golang_org.grpc.status.Error
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ErrMapKey
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.StreamErr

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

open go_etcd_io.etcd.cache.v3 (srvErrOk statusCodeIs)

/-- A context match can pass through only an error with status.Code Unknown.
A status pointer matches neither context sentinel. A wrapper has no GRPCStatus.
The server may subsequently use FromContextError to recover the context code. -/
private theorem v3rpc.passCode (err : GoInterface) (hn : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ srvErrOk err ⊢
      statusCodeIs err (W32 2) ∨ v3rpc.ctxNoMatch err := by
  iintro ⟨#Hctx, #H⟩
  iunfold srvErrOk at H
  icases H with (#Hs | #Hw)
  · ihave ⟨%c, #Hc⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_code err $$ Hs
    ihave #Hcode := Hc
    iunfold statusCodeIs at Hcode
    icases Hcode with (%h | ⟨%ei, %h⟩ | ⟨%ei, %s, %m, %h, #Hstatus⟩)
    · exact absurd h.1 hn
    · ileft; rw [← h.2.2]; iexact Hc
    · obtain ⟨rfl, -⟩ := h
      iunfold status.grpcStatusIs at Hstatus
      icases Hstatus with ⟨%hty, -⟩
      iright
      iapply v3rpc.ctxNoMatch_of_statusPtr ei hty
      iframe Hctx Hs
  · iunfold go_etcd_io.etcd.cache.v3.ctxWrapErr at Hw
    icases Hw with ⟨%pres, %c, %hp, #Hch, -⟩
    cases pres with
    | nil => exact absurd rfl hp
    | cons pre ps =>
      rw [EtcdGrove.fmt.wrapChain_cons]
      icases Hch with ⟨%ii, %he, Houter⟩
      ileft
      unfold statusCodeIs
      iright; ileft
      iexists ii
      icases Houter with (#Hm | ⟨%mid, #Hw, -⟩)
      · iunfold EtcdGrove.fmt.modelErrIs at Hm
        icases Hm with ⟨%x, %hx, -⟩
        ipureintro
        exact ⟨he, by rw [hx]; simp [ErrorStringLeaf.noGRPC], rfl⟩
      · iunfold EtcdGrove.fmt.wrapErrIs at Hw
        icases Hw with ⟨%hm, -⟩
        ipureintro
        exact ⟨he, by rw [hm.2.2.2.2.1]; simp, rfl⟩

/-- Only a hit in the actual error map can return a code other than Unknown.
The map's location and contents allow callers to use facts about its values. -/
abbrev v3rpc.togRPCError.codeOrLookup (err e : GoInterface) : IProp GF :=
  iprop(statusCodeIs e (W32 2) ∨ ∃ (mp : Loc) (M : GMap GoInterface GoInterface),
    globalAddr go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.toGRPCErrorMap ↦□ mp ∗
    (letI := EtcdGrove.v3rpc.errKeys; (mp ↦$□ M : IProp GF)) ∗ ⌜M !! err = some e⌝)

theorem v3rpc.togRPCError.wp_proofCode
    (hIs : errors.Is.spec (GF := GF) (hG := hG))
    (hDE : errors.IsDeadlineExceeded.spec (GF := GF) (hG := hG))
    (hErr : status.Error.spec (GF := GF) (hG := hG))
    (P : GoString → Prop) (L : Prop) (err : GoInterface) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.srvErrIs err ∗ v3rpc.errMsgUnlisted err P ∗ □ (⌜L⌝ -∗ notCtxTree err) }}
      (App (Val (@! v3rpc.togRPCError)) (Val #err))
    {{ (e : GoInterface), RET #e; ⌜e ≠ GoInterface.nil⌝ ∗ srvErrOk e ∗
        v3rpc.grpcErrOut P err e L ∗ v3rpc.togRPCError.codeOrLookup err e }} := by
  wp_start as ⟨#Herr, #HP, #HL⟩
  iunfold v3rpc.srvErrIs at Herr
  icases Herr with ⟨%Hnn, #HIsor, %Hsafe, %ei, %Hei, -⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  -- (nonleaf-status-errs, 2026-11-26) `srvErrOk`, or no context error (`notCtxTree`), which the two
  -- `errors.Is` below then answer `false` of
  -- (kvscw, #84) under the hint `L`, the latter (and so never passed through)
  -- (#101 item 7, stream context (2)) or an error matching no context error (`ctxNoMatch`, which
  -- `notCtxTree` gives), the latter
  ihave #HSv : iprop(((srvErrOk err ∗ ⌜¬ L⌝ ∗ statusCodeIs err (W32 2)) ∗ applyErrIs err) ∨
      v3rpc.ctxNoMatch err) $$ []
  · icases HIsor with (#HIs | #Hnm)
    · by_cases hL : L
      · iright; iapply v3rpc.notCtxTree_ctxNoMatch; iapply HL; ipureintro; exact hL
      · ihave #HSv0 := applyErrIs_srv err $$ HIs
        icases HSv0 with (#HS0 | #HN0)
        · icases v3rpc.passCode err Hnn $$ [$Pctx $HS0] with (#Hcode | #Hnm)
          · ileft; iframe HS0 Hcode HIs
            ipureintro; exact hL
          · iright; iexact Hnm
        · iright; iapply v3rpc.notCtxTree_ctxNoMatch $$ HN0
    · iright; iexact Hnm
  ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  ihave #Pst : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.status $$ []
  · iPkgInit
  ihave #Hinit : (go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.v3rpcInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨#Hmap, -, -, #Hcanc, -⟩
  iunfold go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrMap at Hmap
  icases Hmap with ⟨%mp, %Mg, %kf, %kc, %ka, #Hmp, #HM, #HF, #HC, #HMS, #HMK, #HMv, #HKa, #HMA, -⟩
  ihave #Hctx : (_root_.Perennial.context.isInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pctx
  icases Hctx with ⟨-, -, -, ⟨%de, #Hde, -⟩, -⟩
  iunfold go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ctxCanceledPtr at Hcanc
  icases Hcanc with ⟨%ec, #Hec, %Hecp⟩
  wp_auto
  -- (k8s etcd3 7c-2 part 2, G1-a′) a leaf without `Is` is a tree of itself alone, so that
  -- `errors.Is`'s witness says it is the target
  ihave ⟨%S0, %M0, #Htree0, %HS0, #HSe0⟩ : iprop(∃ (S0 : GoInterface → Prop) (M0 : GoInterfaceOk → Prop),
      _root_.Perennial.errors.errorIsTree (GF := GF) S0 M0 (GoInterface.ok ec) ∗
      ⌜S0 err ∧ _root_.Perennial.errors.TreeTyped S0 (GoInterface.ok ec) ∧
        ((∃ ei : GoInterfaceOk, err = GoInterface.ok ei ∧ _root_.Perennial.errors.isLeafError ei ∧ methodSet ei.ty !! go!"Is" ≠ some (go.Signature [go.error] false [go.bool])) → ∀ ii, S0 (GoInterface.ok ii) →
          (GoInterface.ok ii = GoInterface.ok ec ∨ M0 ii) → err = GoInterface.ok ec)⌝ ∗
      ((srvErrOk err ∗ ⌜¬ L⌝ ∗ statusCodeIs err (W32 2)) ∨
        ⌜∀ ii, S0 (GoInterface.ok ii) → ¬ (GoInterface.ok ii = GoInterface.ok ec ∨ M0 ii)⌝)) $$ []
  · icases HSv with (⟨#HSe, #HIs⟩ | #Hnc)
    rotate_left
    · iunfold v3rpc.ctxNoMatch at Hnc
      icases Hnc with ⟨#Hnc, -⟩
      ihave #Hnm := Hnc $$ %(GoInterface.ok ec) Hec
      iunfold errors.noMatchTree at Hnm
      icases Hnm with ⟨%Sn, %Mn, #Htn, %HSn, -⟩
      iexists Sn, Mn
      iframe Htn
      isplitr
      · ipureintro
        refine ⟨HSn.1, HSn.2.1, fun _ ii hS hor => ?_⟩
        exact absurd hor (fun h => h.elim (HSn.2.2 ii hS).1 (HSn.2.2 ii hS).2)
      iright
      ipureintro
      intro ii hS hor
      exact hor.elim (HSn.2.2 ii hS).1 (HSn.2.2 ii hS).2
    ihave #HIsT := applyErrIs_tree err $$ HIs
    ihave ⟨%S, %M, #Htree, %HS⟩ := HIsT $$ %(GoInterface.ok ec)
    have hTT := HS.2 (fun tii h => by cases h; exact Hecp)
    by_cases hL : (∃ ei : GoInterfaceOk, err = GoInterface.ok ei ∧ _root_.Perennial.errors.isLeafError ei ∧ methodSet ei.ty !! go!"Is" ≠ some (go.Signature [go.error] false [go.bool]))
    · obtain ⟨ei, hei, hl, hIs'⟩ := hL
      iexists (fun x : GoInterface => x = GoInterface.ok ei), (fun _ : GoInterfaceOk => False)
      isplitl
      · iapply _root_.Perennial.errors.errorIsTree_leaf ei _ _ hl hIs'
      isplitr
      rotate_left
      · ileft; iexact HSe
      ipureintro
      refine ⟨hei, ?_, ?_⟩
      · intro ii tii hS0 ht hty
        exact hTT ii tii (by rw [hS0, ← hei]; exact HS.1) ht hty
      · intro _ ii hS0 hor
        rcases hor with h | h
        · rw [hei, ← hS0]; exact h
        · exact h.elim
    · iexists S, M
      iframe Htree
      isplitr
      rotate_left
      · ileft; iexact HSe
      ipureintro
      exact ⟨HS.1, hTT, fun h => absurd h hL⟩
  wp_apply hIs S0 M0 err (GoInterface.ok ec) (fun tii h => by cases h; exact Hecp)
    HS0.2.1 $$ [$Htree0] as %b1 ⟨-, -, %Hw1⟩
  · iframe #; ipureintro; exact HS0.1
  wp_if_destruct
  rotate_left
  · icases HSe0 with (⟨#HSe, %HnL, #Hcode⟩ | %Hno)
    rotate_left
    · exfalso
      obtain ⟨ii, hS0, hor⟩ := Hw1 ec rfl Hecp Hnn (by first | rfl | assumption | simp_all)
      exact Hno ii hS0 hor
    iapply HΦ
    isplitr
    · ipureintro; exact Hnn
    iframe HSe
    isplitr
    rotate_left
    · ileft; iexact Hcode
    iunfold v3rpc.grpcErrOut
    iexists mp, Mg, kf, kc, ka
    iframe #
    ileft
    isplitr
    · ipureintro; rfl
    isplitl
    rotate_left
    · ipureintro; exact HnL
    iunfold v3rpc.ctxPassed
    iintro !> %ei %Hl
    ileft
    obtain ⟨ii, hS0, hor⟩ := Hw1 ec rfl Hecp Hnn (by first | rfl | assumption | simp_all)
    have hE := HS0.2.2 ⟨ei, Hl.1, Hl.2.1, Hl.2.2⟩ ii hS0 hor
    rw [hE]
    iexact Hec
  -- (errors-is-deadline) the tree's `deadlineExceededError`s hold `deadlineExceededError{}`
  ihave ⟨%S1, %M1, #Htree1, %HS1, #HSe1⟩ : iprop(∃ (S1 : GoInterface → Prop) (M1 : GoInterfaceOk → Prop),
      _root_.Perennial.errors.errorIsTree (GF := GF) S1 M1 de ∗
      ⌜S1 err ∧ ((∃ ei : GoInterfaceOk, err = GoInterface.ok ei ∧ _root_.Perennial.errors.isLeafError ei ∧ methodSet ei.ty !! go!"Is" ≠ some (go.Signature [go.error] false [go.bool])) → ∀ ii, S1 (GoInterface.ok ii) →
          (GoInterface.ok ii = de ∨ M1 ii) → err = de) ∧ deTyped S1⌝ ∗
      ((srvErrOk err ∗ ⌜¬ L⌝ ∗ statusCodeIs err (W32 2)) ∨
        ⌜∀ ii, S1 (GoInterface.ok ii) → ¬ (GoInterface.ok ii = de ∨ M1 ii)⌝)) $$ []
  · icases HSv with (⟨#HSe, #HIs⟩ | #Hnc)
    rotate_left
    · iunfold v3rpc.ctxNoMatch at Hnc
      icases Hnc with ⟨-, #Hnc⟩
      ihave #Hnm := Hnc $$ %de Hde
      iunfold errors.noMatchTree at Hnm
      icases Hnm with ⟨%Sn, %Mn, #Htn, %HSn, -⟩
      iexists Sn, Mn
      iframe Htn
      isplitr
      · ipureintro
        refine ⟨HSn.1, fun _ ii hS hor => ?_, HSn.2.1⟩
        exact absurd hor (fun h => h.elim (HSn.2.2 ii hS).1 (HSn.2.2 ii hS).2)
      iright
      ipureintro
      intro ii hS hor
      exact hor.elim (HSn.2.2 ii hS).1 (HSn.2.2 ii hS).2
    ihave #HIsDE := applyErrIs_treeDE err $$ HIs
    ihave ⟨%S', %M', #Htree', %HS'⟩ := HIsDE $$ %de
    by_cases hL : (∃ ei : GoInterfaceOk, err = GoInterface.ok ei ∧ _root_.Perennial.errors.isLeafError ei ∧ methodSet ei.ty !! go!"Is" ≠ some (go.Signature [go.error] false [go.bool]))
    · obtain ⟨ei, hei, hl, hIs'⟩ := hL
      iexists (fun x : GoInterface => x = GoInterface.ok ei), (fun _ : GoInterfaceOk => False)
      isplitl
      · iapply _root_.Perennial.errors.errorIsTree_leaf ei _ _ hl hIs'
      isplitr
      rotate_left
      · ileft; iexact HSe
      ipureintro
      refine ⟨hei, ?_, ?_⟩
      · intro _ ii hS1 hor
        rcases hor with h | h
        · rw [hei, ← hS1]; exact h
        · exact h.elim
      · intro ii hS1
        exact HS'.2 ii (by rw [hS1, ← hei]; exact HS'.1)
    · iexists S', M'
      iframe Htree'
      isplitr
      rotate_left
      · ileft; iexact HSe
      ipureintro
      exact ⟨HS'.1, fun h => absurd h hL, HS'.2⟩
  wp_apply hDE S1 M1 err de $$ [$Htree1] as %b2 %Hw2
  · iframe #; ipureintro; exact ⟨HS1.1, HS1.2.2⟩
  wp_if_destruct
  rotate_left
  · icases HSe1 with (⟨#HSe, %HnL, #Hcode⟩ | %Hno)
    rotate_left
    · exfalso
      obtain ⟨ii, hS1, hor⟩ := Hw2 (by first | rfl | assumption | simp_all)
      exact Hno ii hS1 hor
    iapply HΦ
    isplitr
    · ipureintro; exact Hnn
    iframe HSe
    isplitr
    rotate_left
    · ileft; iexact Hcode
    iunfold v3rpc.grpcErrOut
    iexists mp, Mg, kf, kc, ka
    iframe #
    ileft
    isplitr
    · ipureintro; rfl
    isplitl
    rotate_left
    · ipureintro; exact HnL
    iunfold v3rpc.ctxPassed
    iintro !> %ei %Hl
    iright
    obtain ⟨ii, hS1, hor⟩ := Hw2 (by first | rfl | assumption | simp_all)
    have hE := HS1.2.1 ⟨ei, Hl.1, Hl.2.1, Hl.2.2⟩ ii hS1 hor
    rw [hE]
    iexact Hde
  wp_apply v3rpc.wp_errMap_lookup2_at _ _ _ Hsafe $$ HM as -
  cases hk : Mg !! err with
  | some v =>
    simp only [Option.getD_some, Option.isSome_some, decide_true]
    wp_auto
    iapply HΦ
    ihave %HMne := go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrMapOk_ne $$ HMv
    isplitr
    · ipureintro; exact HMne err v hk
    isplitr
    · iapply go_etcd_io.etcd.cache.v3.srvErrOk_of_statusErrOk
      iapply HMS; ipureintro; exact hk
    isplitr
    rotate_left
    · iright; iexists mp, Mg; iframe Hmp HM %hk
    iunfold v3rpc.grpcErrOut
    iexists mp, Mg, kf, kc, ka
    iframe #
    iright; ileft
    ipureintro; exact hk
  | none =>
    simp only [Option.getD_none, Option.isSome_none]
    wp_auto
    subst Hei
    -- (kvscw, #84) unmapped, so the value of no variable of `grpcErrKeyGlobals` (each a key)
    ihave #HP : v3rpc.errMsgP (GF := GF) (GoInterface.ok ei) P $$ []
    · iunfold v3rpc.errMsgUnlisted at HP
      iapply HP
      iintro %g %hg #Hg
      ihave %Hin := HMK $$ %g %(GoInterface.ok ei) %hg Hg
      simp [hk] at Hin
    iunfold v3rpc.errMsgP at HP
    icases HP with ⟨%ei', %Hei', #HPM⟩
    cases Hei'
    wp_apply HPM as %msg %Hmsg
    wp_bind (App (App (Val #(functions google_golang_org.grpc.status.Error [])) (Val #(W32 2))) (Val #msg))
    iapply (hErr (W32 2) msg) $$ [] 
    · iframe #
      ipureintro
      simp only [google_golang_org.grpc.codes.OK]
      exact fun h => absurd (go.intoVal_inj h) (by decide)
    inext
    iintro %e ⟨%He, #Hse, #Hd, -, -, #Hcode, -⟩
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; exact He
    ihave #Hse' := go_etcd_io.etcd.cache.v3.srvErrOk_of_statusErrOk _ $$ Hse
    iframe Hse'
    isplitr
    rotate_left
    · ileft; iexact Hcode
    iunfold v3rpc.grpcErrOut
    iexists mp, Mg, kf, kc, ka
    iframe #
    iright; iright
    isplitr
    · ipureintro; exact hk
    first
      | (iexists msg; iframe Hd; ipureintro; exact Hmsg)
      | (ipureintro; exact Hmsg)

theorem v3rpc.togRPCError.wp_proof
    (hIs : errors.Is.spec (GF := GF) (hG := hG))
    (hDE : errors.IsDeadlineExceeded.spec (GF := GF) (hG := hG))
    (hErr : status.Error.spec (GF := GF) (hG := hG)) :
    v3rpc.togRPCError.spec (GF := GF) (hG := hG) := by
  intro P L err
  iintro %Φ H HΦ
  iapply (v3rpc.togRPCError.wp_proofCode hIs hDE hErr P L err) $$ H
  inext
  iintro %e ⟨Hne, Hse, Hout, -⟩
  iapply HΦ
  iframe Hne Hse Hout

/-- The status evidence for callers that do not inspect the description. -/
theorem v3rpc.togRPCError_plainCode
    (hIs : errors.Is.spec (GF := GF) (hG := hG))
    (hDE : errors.IsDeadlineExceeded.spec (GF := GF) (hG := hG))
    (hErr : status.Error.spec (GF := GF) (hG := hG)) (err : GoInterface) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.srvErrIs err }}
      (App (Val (@! v3rpc.togRPCError)) (Val #err))
    {{ (e : GoInterface), RET #e; ⌜e ≠ GoInterface.nil⌝ ∗ srvErrOk e ∗
        v3rpc.togRPCError.codeOrLookup err e }} := by
  wp_start_folded as #Herr
  ihave #HP := v3rpc.errMsgP_of_srvErrIs err $$ Herr
  ihave #HP := v3rpc.errMsgUnlisted_of_errMsgP err _ $$ HP
  wp_apply (v3rpc.togRPCError.wp_proofCode hIs hDE hErr (fun _ => True) False err) $$ []
    as %e ⟨%Hne, #Hse, -, Hcode⟩
  · iframe #; iintro !> %hF; exact hF.elim
  iapply HΦ
  iframe %Hne Hse Hcode

end proof

end EtcdGrove
end Perennial
