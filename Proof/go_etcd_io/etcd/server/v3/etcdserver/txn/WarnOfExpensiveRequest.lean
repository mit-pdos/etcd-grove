/-
Proof of the spec of the same name (`util.go`, translated; 2026-12-28: it was the trust-boundary axiom
`txn.WarnOfExpensiveRequest.implOk`), over `InternalRaftStringer.String`'s spec. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.WarnOfExpensiveRequest
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.isNil
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftStringer__String
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.warnOfExpensiveGenericRequest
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
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.txn.Assumptions]

theorem txn.WarnOfExpensiveRequest.wp_proof [HasExt reflectExt]
    (hNil : txn.isNil.spec (GF := GF) (hG := hG))
    (hStr : InternalRaftStringer.String.spec (GF := GF) (hG := hG))
    (hGen : txn.warnOfExpensiveGenericRequest.spec (GF := GF) (hG := hG)) :
    txn.WarnOfExpensiveRequest.spec (GF := GF) (hG := hG) := by
  intro lg d now req resp err P
  wp_start as ⟨#Hlg, ⟨%sp, %p, %Hreq, Hsp, %rq, #Hrq, #Huf⟩, HP, Hresp⟩
  obtain ⟨rfl, Hp⟩ := Hreq
  ipersist Hsp
  imod machineClockLb_min with #Hmclk
  ihave #Hpp : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Hs : txn.stringerOk (GF := GF)
      (interface.mkOk (go.GoType.PointerType etcdserverpb.InternalRaftStringer.ty) #sp) $$ []
  · iunfold txn.stringerOk
    iexists _
    isplitr; · ipureintro; rfl
    iintro !> %Φ' !> - HΦ'
    wp_apply (hStr sp p) $$ [] as %str -
    · iframe Hsp
      isplitr; · ipureintro; exact Hp
      iexists rq
      iframe #
    iapply HΦ'
    itrivial
  (try wp_auto)
  wp_apply (time.wp_Since _) $$ [$Hmclk] as %el -
  wp_if_destruct
  · (try wp_auto)
    iapply HΦ
    iexact HP
  icases Hresp with (%Hn | ⟨%T, %l, %Hl, Hsz⟩)
  · subst Hn
    (try wp_auto)
    wp_apply hNil.2
    (try wp_auto)
    wp_apply hGen
    · iframe Hs; iexact Hlg
    iapply HΦ
    iexact HP
  subst Hl
  (try wp_auto)
  wp_apply hNil.1
  wp_join iprop(∃ rs : GoString, resp_ptr ↦ rs ∗
      respMsg_ptr ↦ interface.mkOk (go.GoType.PointerType T) #l ∗ P)
    with [resp respMsg HP Hsz] as ⟨%rs, resp, respMsg, HP⟩
  · (try wp_auto)
    icases Hsz with (%Hn | #Hsz)
    · exact absurd Hn Hif
    (try wp_auto)
    iunfold txn.sizeOk at Hsz
    wp_apply Hsz $$ [$HP $Hpp] as %n HP
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_apply fmt.wp_Sprintf_pure _root_.Perennial.fmt.wp_Sprintf go!"size:%d"
      [.lit go!"size:", .dir none _root_.Perennial.fmt.verb_d] _ _ _ _
      (by fmt_encode) (by fmt_fits) (.int _ _ _ _ (.int _) .nil) $$ [$Hasl] as %s ⟨-, -⟩
    (try wp_auto)
    isplitr; · ipureintro; rfl
    iexists _; iframe resp respMsg HP
  (try wp_auto)
  wp_apply hGen
  · iframe Hs; iexact Hlg
  iapply HΦ
  iexact HP

end proof

end EtcdGrove
end Perennial
