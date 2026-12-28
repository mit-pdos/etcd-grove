/-
**A client error can be read** (discovery, 2026-12-28): the error of a KV call (`kvErr`) is `errReadable`. `statusErrOk` says
that it is a leaf whose `Error()` returns and that its type has no `Format`; that the type has no `Errors() []error` is
goose's method sets at the four types a client error has (`clientErrTys`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvKVConn
public import Proof.errors.ErrReadable

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.cache.v3 (statusErrOk)

section readable
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- No client error's type has an `Errors() []error` method. -/
theorem clientErrTys_noErrors (T : go.GoType) (h : T ∈ clientErrTys) :
    methodSet T !! go!"Errors" ≠ some (go.Signature [] false [go.GoType.SliceType go.error]) := by
  simp only [clientErrTys, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> err_method

/-- See the file header. -/
theorem clientErr_errReadable (err : GoInterface) (hne : err ≠ GoInterface.nil) (h : clientErr err) :
    statusErrOk (GF := GF) err ⊢ errReadable err := by
  cases err with
  | nil => exact absurd rfl hne
  | ok e =>
    iintro #H
    iunfold statusErrOk at H
    ihave ⟨⟨%m, #Hm⟩, %hl, -, %hF, %hty, -⟩ := H $$ %e %rfl
    iapply errReadable_intro _ (clientErrTys_noErrors _ (h.2 e rfl).2.2)
    isplitr
    · unfold fmtErrorOk
      isplitr
      · ipureintro; exact hF
      rw [show fmt.stringMethodSpec (GF := GF) e go!"Error" = go_etcd_io.etcd.cache.v3.errorStringSpec e from rfl]
      iapply go_etcd_io.etcd.cache.v3.errorMsgIs_errorStringSpec $$ Hm
    · iapply errTreeAs_leaf e hl
      exact hty.2.2

end readable

section kv
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- A KV call's error. -/
theorem kvErr_errReadable (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    kvErr (GF := GF) err ⊢ errReadable err := by
  unfold kvErr
  iintro ⟨%h, #H, -⟩
  iapply clientErr_errReadable err hne h $$ H

end kv

end EtcdGrove
end Perennial
