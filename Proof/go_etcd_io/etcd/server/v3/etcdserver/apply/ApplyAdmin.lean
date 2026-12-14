/-
**`a.Apply(r, shouldApplyV3)` on an admitted admin request in the mode `on`** (the auth plan's
E2o, 2026-10-26; `notes/decisions.md`, "E2o of the auth plan"). Lean-first (no Rocq counterpart).

A second triple of `apply.uberApplier.Apply` (`uber_applier.go`), beside its spec
(`Spec/.../apply/uberApplier__Apply.lean`), for the requests the mode `on` admits by their shape
(`adminKindOk`): the current applier's `Apply` (the chain's `applierTriples` clause, which takes
any `applyFunc` with a triple of its own) runs `dispatch` through its admin triple
(`dispatch.adminSpec`, `DispatchAdmin.lean`), whose admin triples of the current applier come from
the base applier's and the current applier's shape (`applierAdmin_curG`). The auth layer's admin
check either passes (the request's admin outcome, `adminDone`) or rejects the request (the
authority, its receipt and `W` back). The current chain is unchanged (`dispatch` keeps it).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.uberApplier__Apply
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.DispatchAdmin

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The admin outcome of `Apply`'s result** `ar` for the outcome `out` (the auth plan's E2o):
a dispatched request's `adminDone` (its step or the model's refusal); a rejected or skipped one
ran nothing, and the authority with its fuel and the unspent receipt come back. -/
def apply.adminOut (Own : auth.AuthNames → List auth.AuthState → IProp GF) (γa : auth.AuthNames) (M : auth.AuthMode)
    (hs : List auth.AuthState) (rq : apply.IRRModel) (v3 : Bool) (ar : Loc) (k : Prop) :
    apply.ApplyOut → IProp GF
  | .dispatched _ _ => apply.adminDone Own γa M hs rq v3 ar k
  | _ => iprop(Own γa hs ∗ ⧗ 1)

variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **`a.Apply(r, shouldApplyV3)` on an admitted admin request in the mode `on γa`** (see the
file header): `Apply.spec`'s precondition but for the KV floor, the store's write token, the rest
buckets and the certificates (which an admin request does not use), with `adminKindOk rq` in place
of `rqOk`, the auth store's admin step facts (`isAuthSteps`, for the base applier's admin triples),
the authority with its fuel, a time receipt (the admin step's cost) and the store's write
resource `W`; its postcondition is `Apply.spec`'s but for the rest buckets (which an admin request
leaves, `restAfter_other`), with `W` back and the admin outcome (`adminOut`). (Strict M1, 2026-11-06:
as `Apply.spec`, `kvOwnPre` and the thread's token in place of `kvOwn ∗ cPre v3 E.P E.f …`, the
token and a reader token of the backend back.) -/
abbrev apply.uberApplier.Apply.adminSpec : Prop :=
  ∀ (AG : Prop) (E : apply.AEnv GF) (Ch : apply.KChan GF) (p : Loc) (opts : go_etcd_io.etcd.server.v3.etcdserver.apply.ApplierOptions)
    (x : apply.ApplyKV) (r : Loc) (rq : apply.IRRModel) (skip v3 : Bool)
    (Pre Q Post : IProp GF) (W : IProp GF) (γa : auth.AuthNames) (hs : List auth.AuthState)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) (T : List w64) (cl : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ apply.uberIs E Ch p opts ∗
      apply.irrWrapperFullIs r rq skip ∗ apply.uberOwn E Ch p x.chain ∗
      apply.kvOwnPre v3 E Ch x.chain rq x.log T (fun _ => True) Pre Q Post cl ∗ apply.applyTok E ∗
      (∃ base : GoInterface, structFieldRef uberApplier go!"applyV3base" p ↦□ base ∗
        apply.applierAdmin E (apply.baseChain E.authOn) base W Own AG) ∗
      ⌜E.authMode = .on γa ∧ apply.adminKindOk rq ∧ apply.dispatchOk E.authOn rq ∧
        receiptBound GF ≤ 2 ^ 48 ∧ (apply.needAdminPermission rq = true → AG)⌝ ∗ ⌜skip = true → rq.txn.isSome = true⌝ ∗
      Own γa hs ∗ ⧗ 1 ∗ apply.adminWTs E ∗ W ∗ (if v3 then apply.adminExtra E γa rq hs Pre else iprop(True)) }}
    (App (App (Val (p @!! go.GoType.PointerType uberApplier.ty @!! go!"Apply")) (Val #r)) (Val #v3))
  {{ (ar : Loc), RET #ar; apply.applyTok E ∗ apply.bkRTOf E ∗
    ∃ (x' : apply.ApplyKV) (out : apply.ApplyOut) (k : Prop),
      apply.uberOwn E Ch p x'.chain ∗ apply.kvOwn E x'.log ∗ apply.cPost v3 Pre Post k ∗
      ⌜apply.applyStep rq v3 x x' out ∧ (out = .rejected ∨ ∃ o, out = .dispatched o skip)⌝ ∗
      apply.resTrace ar ∗ apply.applyResultIs rq v3 x.log ar out ∗
      apply.applyAuthRes E.authMode x.chain rq v3 out ∗ W ∗
      apply.adminOut Own γa E.authMode hs rq v3 ar k out }}

end defs

/-- An admitted admin request is not a KV request. -/
theorem apply.adminKindOk_nonKV (rq : apply.IRRModel) (h : apply.adminKindOk rq) :
    apply.isKVKind (apply.dispatchKind rq) = false := by
  unfold apply.adminKindOk at h
  split at h <;> simp_all [apply.isKVKind]

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

theorem apply.uberApplier.Apply.wp_admin
    (hD : apply.uberApplier.dispatch.adminSpec (GF := GF) (hG := hG)) :
    apply.uberApplier.Apply.adminSpec (GF := GF) (hG := hG) := by
  intro AG E Ch p opts x r rq skip v3 Pre Q Post W γa hs Own T cl
  wp_start as ⟨#Hu, #Hw, Hown, Hkv, Htt, #Hst, %Hok, %Hskip, Ho, Hrc, Hwb, HW, Hx⟩
  -- the chain's `Apply` takes the applier's view of the request (`irrWrapperIs`); `dispatch` the full one (`Hw`)
  ihave #Hww := apply.irrWrapperFullIs_weak _ _ _ $$ Hw
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply $$ []
  · iPkgInit
  iunfold apply.uberOwn at Hown
  icases Hown with ⟨%a, Ha, #HsW, %HcE, #Hsh⟩
  ihave #Hs := apply.applierSpecW_at _ _ _ $$ HsW
  ihave #Had := apply.applierAdmin_curG E W Own p x.chain a $$ [Hst Hsh]
  · iframe #
  ihave #Hs' := Hs
  iunfold apply.applierSpec at Hs'
  icases Hs' with ⟨%ai, %Hai, #Ht⟩
  subst Hai
  iunfold apply.applierTriples at Ht
  icases Ht with ⟨-, -, -, -, -, -, -, -, -, -, #HApply, -⟩
  wp_auto
  iapply wp_fupd
  wp_apply HApply $$ %r %rq %skip %v3
      %(methods (go.GoType.PointerType uberApplier.ty) go!"dispatch" #p)
      %(iprop(structFieldRef uberApplier go!"applyV3" p ↦ (GoInterface.ok ai) ∗
        apply.kvOwnPre v3 E Ch x.chain rq x.log T (fun _ => True) Pre Q Post cl ∗ apply.applyTok E ∗
        Own γa hs ∗ ⧗ 1 ∗ apply.adminWTs E ∗ W ∗ (if v3 then apply.adminExtra E γa rq hs Pre else iprop(True))))
      %(fun ar => iprop(apply.applyTok E ∗ apply.bkRTOf E ∗
        structFieldRef uberApplier go!"applyV3" p ↦ (GoInterface.ok ai) ∗
        ∃ (o : apply.Outcome) (k : Prop), apply.kvOwn E (o.logAfter x.log) ∗ apply.cPost v3 Pre Post k ∗
          ⌜apply.dispatchStep x.chain rq v3 x.log o⌝ ∗ apply.resTrace ar ∗
          apply.dispatchResult rq v3 x.log skip ar o ∗ W ∗ apply.adminDone Own γa E.authMode hs rq v3 ar k))
      [Ha Hkv Htt Ho Hrc Hwb HW Hx] as %ar Hpost
  · iframe Hww Ha Hkv Htt Ho Hrc Hwb HW Hx
    isplitr
    · iapply apply.rdLend_kvOwnPre
    imodintro
    iintro %Φ' ⟨Hres, Ha, Hkv, Htt, Ho, Hrc, Hwb, HW, Hx⟩ HΦ'
    iapply (hD AG E Ch p opts x.chain (.ok ai) r rq skip v3 x.log Pre Q Post (apply.principalOf rq) W γa hs Own T apply.noRd cl)
      $$ [Hres Ha Hkv Htt Ho Hrc Hwb HW Hx]
    · iframe #
      iframe Hres Ha Hkv Htt Ho Hrc Hwb HW Hx
      ipureintro
      obtain ⟨h1, h2, h3, h4, h5⟩ := Hok
      exact ⟨⟨h1, h2, h3, h4, h5, fun _ => rfl⟩, HcE⟩
    inext
    iintro %ar ⟨Htt, Hrt, Hres, Ha, Hrest⟩
    iapply HΦ'
    simp only []
    iframe Htt Hrt Hres Ha Hrest
  icases Hpost with (⟨⟨Htt, Hrt, Ha', %o, %k, Hkv, HPP, %Hst', Htr, Hres, HW, Hdone⟩, #Hadm⟩ |
    ⟨%Hna, ⟨Ha, Hkv, Htt, Ho, Hrc, Hwb, HW, -⟩, Hrej⟩)
  · imodintro
    iapply HΦ
    iframe Htt Hrt
    iexists ⟨o.logAfter x.log, x.chain, x.crev⟩, (.dispatched o skip), k
    simp only [apply.applyResultIs, apply.applyAuthRes, apply.adminOut]
    iframe Hkv HPP Htr Hres HW Hdone Hadm
    isplitl [Ha']
    · iunfold apply.uberOwn; iexists _; iframe Ha' HsW Hsh; ipureintro; exact HcE
    isplitr
    · ipureintro
      exact ⟨⟨Hskip, Hst', rfl, Or.inl rfl, (apply.dispatchCrev_nonCmp _ _ _ _
        (fun h => by have := Hok.2.1; simp [apply.adminKindOk, h] at this)).symm⟩, Or.inr ⟨o, rfl⟩⟩
    iintro %_
    iapply (apply.chainClass_nonKV _ _ _ _ _ (apply.adminKindOk_nonKV rq Hok.2.1))
  · iunfold apply.rejectResultIs at Hrej
    icases Hrej with ⟨%Harn, %v, Hv, %Hvf, #HeI⟩
    ipersist Hv
    ihave ⟨Hkv, Hrt, HPre⟩ := apply.kvOwnPre_kvOwn v3 E _ _ _ x.log _ Pre Q Post $$ Hkv
    imodintro
    iapply HΦ
    iframe Htt Hrt
    iexists x, .rejected, True
    simp only [apply.applyResultIs, apply.applyAuthRes, apply.adminOut]
    iframe Hkv Ho Hrc HW
    isplitl [Ha]
    · iunfold apply.uberOwn; iexists _; iframe Ha HsW Hsh; ipureintro; exact HcE
    isplitl [HPre]
    · iapply (apply.cPost_of_pre _ _ _ True trivial)
      iexact HPre
    isplitr
    · ipureintro; exact ⟨⟨Hna, rfl⟩, by simp⟩
    isplitl []
    · iapply apply.resTrace_err ar v Hvf.1 $$ Hv
    iunfold apply.rejectedResultIs
    isplitr
    · ipureintro; exact Harn
    iexists v
    iframe Hv HeI
    ipureintro; exact Hvf


end proof

end EtcdGrove
end Perennial
