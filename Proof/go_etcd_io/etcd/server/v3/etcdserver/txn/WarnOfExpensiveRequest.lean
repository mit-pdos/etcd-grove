/-
Proof of the spec of the same name (`util.go`, translated; smallax, 2026-12-10, #92 7591084506: until then
a trust-boundary axiom), over `etcdserverpb.InternalRaftStringer.String`'s boundary spec. Lean-first (no
Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.WarnOfExpensiveRequest
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.isNil
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.warnOfExpensiveGenericRequest
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftStringer__String
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.WarnStringer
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

theorem txn.WarnOfExpensiveRequest.wp_proof
    (hNil : txn.isNil.spec (GF := GF) (hG := hG))
    (hGen : txn.warnOfExpensiveGenericRequest.spec (GF := GF) (hG := hG))
    (hIRS : etcdserverpb.InternalRaftStringer.String.spec (GF := GF) (hG := hG)) :
    txn.WarnOfExpensiveRequest.spec (GF := GF) (hG := hG) := by
  intro lg d now req resp err P
  wp_start as ⟨#Hlg, Hreq, HP, Hresp⟩
  icases Hreq with ⟨%sp, %p, ⟨%Hreq, %Hp⟩, Hsp, %rq, #Hfull, #Huf⟩
  subst Hreq
  imod ((typedPointsto_dfractional (GF := GF) sp _).dfractional_persist _) $$ Hsp with #Hsp
  imod machineClockLb_min with #Hmclk
  ihave #Hpp : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Hstr := txn.stringerOk_irs hIRS sp p rq Hp $$ [$Hpb $Hsp $Hfull $Huf]
  (try wp_auto)
  wp_apply (time.wp_Since _) $$ [$Hmclk] as %el -
  wp_if_destruct
  · (try wp_auto)
    iapply HΦ
    iexact HP
  (try wp_auto)
  icases Hresp with (%Hn | ⟨%T, %l, %Hl, Hl⟩)
  · subst Hn
    wp_apply hNil.2
    (try wp_auto)
    wp_apply hGen
    · iframe Hstr; iexact Hlg
    iapply HΦ
    iexact HP
  subst Hl
  wp_apply hNil.1
  wp_join iprop(∃ rs : GoString, resp_ptr ↦ rs ∗ respMsg_ptr ↦
      interface.mkOk (go.GoType.PointerType T) #l ∗ P)
    with [resp respMsg HP Hl] as ⟨%rs, resp, respMsg, HP⟩
  · (try wp_auto)
    icases Hl with (%Hn | #Hsz)
    · exact absurd (decide_eq_true Hn) (by simpa using Hif)
    (try wp_auto)
    iunfold txn.sizeOk at Hsz
    wp_apply Hsz $$ [$HP $Hpp] as %n HP
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_apply fmt.wp_Sprintf_pure _root_.Perennial.fmt.wp_Sprintf go!"size:%d"
      [.lit go!"size:", .dir none _root_.Perennial.fmt.verb_d] _ _ _ _ (by fmt_encode) ?fits ?pa
      $$ [$Hasl] as %s ⟨-, -⟩
    case pa => exact (.int _ _ _ _ (.int _) .nil)
    case fits => fmt_fits
    (try wp_auto)
    isplitr; · ipureintro; rfl
    iexists _; iframe resp respMsg HP
  (try wp_auto)
  wp_apply hGen
  · iframe Hstr; iexact Hlg
  iapply HΦ
  iexact HP

end proof

end EtcdGrove
end Perennial
