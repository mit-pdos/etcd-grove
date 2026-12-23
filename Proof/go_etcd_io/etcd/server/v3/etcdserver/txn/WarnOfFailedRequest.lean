/-
Proof of the spec of the same name (`server/etcdserver/txn/util.go`, translated; as-warnof, #102, 2026-12-23: it was a
trust-boundary axiom over an `opaque` body). The request's `String()` is `InternalRaftStringer.String`'s. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.WarnOfFailedRequest
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.isNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftStringer__String
public import Spec.go_uber_org.zap.Duration
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Warn
public import Perennial.Proof.fmt.Link
public import Proof.fmt.SprintfPure

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.txn.Assumptions]

theorem txn.WarnOfFailedRequest.wp_proof [HasExt reflectExt]
    (hStringer : InternalRaftStringer.String.spec (GF := GF) (hG := hG))
    (hNil : txn.isNil.spec (GF := GF) (hG := hG))
    (hNil0 : txn.isNil.specNil (GF := GF) (hG := hG))
    (hDur : zap.Duration.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG)) :
    txn.WarnOfFailedRequest.spec (GF := GF) (hG := hG) := by
  intro lg now req resp err P
  have hN : {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.txn ∗ P ∗
      (⌜resp = GoInterface.nil⌝ ∨ ∃ (T : go.GoType) (l : Loc),
        ⌜resp = interface.mkOk (go.GoType.PointerType T) #l⌝ ∗ (⌜l = null⌝ ∨ txn.sizeOk resp P)) }}
      (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.txn.isNil)) (Val #resp))
      {{ (n : Nat), RET #(decide (n = 0)); P ∗ (⌜n = 0⌝ ∨ txn.sizeOk resp P) }} := by
    iintro %Φ ⟨#Hpkg, HP, Hresp⟩ HΦ
    icases Hresp with (%Hn | ⟨%T, %l, %Hr, Hsz⟩)
    · subst Hn
      wp_apply hNil0
      rw [show true = decide ((0 : Nat) = 0) from rfl]
      iapply HΦ
      iframe HP
      ileft; ipureintro; rfl
    · subst Hr
      wp_apply hNil
      rw [show decide (l = null) = decide ((if l = null then 0 else 1 : Nat) = 0) by split <;> simp_all]
      iapply HΦ
      iframe HP
      icases Hsz with (%Hl | Hsz)
      · ileft; ipureintro; simp [Hl]
      · iright; iexact Hsz
  wp_start as ⟨#Hlg, ⟨%sp, %p, %Hreq, Hsp, %rq, #Hfull, #Huf⟩, HP, Hresp⟩
  obtain ⟨rfl, Hp⟩ := Hreq
  ipersist Hsp
  imod machineClockLb_min with #Hmclk
  ihave #Hpp : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply hN $$ [$HP $Hresp] as %nz ⟨HP, Hsz⟩
  (try wp_auto)
  wp_join iprop(∃ rs : GoString, resp_ptr ↦ rs ∗ respMsg_ptr ↦ resp ∗ P)
    with [resp respMsg HP Hsz] as ⟨%rs, resp, respMsg, HP⟩
  · (try wp_auto)
    icases Hsz with (%Hn | #Hsz)
    · exact absurd Hn (by assumption)
    iunfold txn.sizeOk at Hsz
    wp_apply Hsz $$ [$HP $Hpp] as %n HP
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    (try wp_auto)
    wp_apply fmt.wp_Sprintf_pure _root_.Perennial.fmt.wp_Sprintf go!"size:%d"
      [.lit go!"size:", .dir none _root_.Perennial.fmt.verb_d] _ _ _ _ (by fmt_encode) ?fits ?pa
      $$ [$Hasl] as %s ⟨-, -⟩
    case pa => exact (.int _ _ _ _ (.int _) .nil)
    case fits => fmt_fits
    (try wp_auto)
    isplitr; · ipureintro; rfl
    iexists _; iframe resp respMsg HP
  wp_apply (time.wp_Since _) $$ [$Hmclk] as %el -
  (try wp_auto)
  wp_apply hDur as %_ -
  wp_apply (hStringer sp p rq) $$ [$Hsp $Hfull $Huf] as %str -
  wp_apply hStr as %_ -
  wp_apply hStr as %_ -
  wp_apply hErr as %_ -
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %_ ⟨-, -⟩
  (try wp_auto)
  wp_apply hWarn
  · iexact Hlg
  (try wp_auto)
  iapply HΦ
  iexact HP

end proof

end EtcdGrove
end Perennial
