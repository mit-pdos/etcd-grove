/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/InternalRaftStringer__String.lean`, over the translated body: the seven
kinds of request with something to redact are formatted by `fmt.Sprintf` of the header's `String()` and the fields kept, the
others by the request's own `String()`. Lean-first (no Rocq counterpart); as-warnof, 2026-12-23.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftStringer__String
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestHeader__String
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftRequest__String
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.NewLoggablePutRequest
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.loggablePutRequest__String
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.NewLoggableTxnRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvStringer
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
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

theorem InternalRaftStringer.String.wp_proof [HasExt reflectExt]
    (wp_header : RequestHeader.String.spec (GF := GF) (hG := hG))
    (wp_req : InternalRaftRequest.String.spec (GF := GF) (hG := hG))
    (wp_putL : NewLoggablePutRequest.spec (GF := GF) (hG := hG))
    (wp_putS : loggablePutRequest.String.spec (GF := GF) (hG := hG))
    (wp_txnL : NewLoggableTxnRequest.spec (GF := GF) (hG := hG)) :
    InternalRaftStringer.String.spec (GF := GF) (hG := hG) := by
  intro s p rq
  wp_start as ⟨#Hs, #Hfull, #Huf⟩
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave ⟨%h, #Hh, #HhS⟩ := apply.irrHeader_ro p rq $$ [$Hfull $Huf]
  iunfold apply.headerStrOk at HhS
  ihave ⟨%qp, #Fp, #Hput⟩ := apply.irrPut_ro p rq $$ [$Hfull $Huf]
  ihave ⟨%qt, #Ft, #Htxn⟩ := apply.irrTxn_ro p rq $$ [$Hfull $Huf]
  ihave #Hw := apply.internalRaftRequestFullIs_weak p rq $$ Hfull
  ihave #Hred := apply.irrRedacted_of p rq $$ Hw
  iunfold apply.irrRedactedIs at Hred
  icases Hred with ⟨⟨%q1, #F1, #C1⟩, ⟨%q2, #F2, #C2⟩, ⟨%q3, #F3, #C3⟩, ⟨%q4, #F4, #C4⟩, ⟨%q5, #F5, #C5⟩⟩
  iStructNamed Hs
  wp_auto
  wp_if_destruct
  · icases C1 with (%hn | ⟨%id, %ttl, #A, #B⟩)
    · simp [hn] at Hif
    (try wp_auto)
    wp_apply (wp_header h) $$ [$HhS] as %hs -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %al ⟨Hal, -⟩
    (try wp_auto)
    wp_apply fmt.wp_Sprintf_pure _root_.Perennial.fmt.wp_Sprintf go!"header:<%s> lease_grant:<ttl:%d-second id:%016x>"
      [.lit go!"header:<", .dir none _root_.Perennial.fmt.verb_s, .lit go!"> lease_grant:<ttl:", .dir none _root_.Perennial.fmt.verb_d, .lit go!"-second id:", .dir (some 16) _root_.Perennial.fmt.verb_x, .lit go!">"] _ _ _ _ (by fmt_encode) ?fits ?pa
      $$ [$Hal] as %r ⟨-, -⟩
    case pa => exact (.str _ _ _ (.int _ _ _ _ (.int64 _) (.int _ _ _ _ (.int64 _) .nil)))
    case fits => fmt_fits
    (try wp_auto)
    iapply HΦ
    itrivial
  (try wp_auto)
  wp_if_destruct
  · icases C2 with (%hn | ⟨%id, #A⟩)
    · simp [hn] at Hif
    (try wp_auto)
    wp_apply (wp_header h) $$ [$HhS] as %hs -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %al ⟨Hal, -⟩
    (try wp_auto)
    wp_apply fmt.wp_Sprintf_pure _root_.Perennial.fmt.wp_Sprintf go!"header:<%s> lease_revoke:<id:%016x>"
      [.lit go!"header:<", .dir none _root_.Perennial.fmt.verb_s, .lit go!"> lease_revoke:<id:", .dir (some 16) _root_.Perennial.fmt.verb_x, .lit go!">"] _ _ _ _ (by fmt_encode) ?fits ?pa
      $$ [$Hal] as %r ⟨-, -⟩
    case pa => exact (.str _ _ _ (.int _ _ _ _ (.int64 _) .nil))
    case fits => fmt_fits
    (try wp_auto)
    iapply HΦ
    itrivial
  (try wp_auto)
  wp_if_destruct
  · icases C3 with (%hn | ⟨%n, %t, #A, #B⟩)
    · simp [hn] at Hif
    (try wp_auto)
    wp_apply (wp_header h) $$ [$HhS] as %hs -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %al ⟨Hal, -⟩
    (try wp_auto)
    wp_apply fmt.wp_Sprintf_pure _root_.Perennial.fmt.wp_Sprintf go!"header:<%s> authenticate:<name:%s simple_token:%s>"
      [.lit go!"header:<", .dir none _root_.Perennial.fmt.verb_s, .lit go!"> authenticate:<name:", .dir none _root_.Perennial.fmt.verb_s, .lit go!" simple_token:", .dir none _root_.Perennial.fmt.verb_s, .lit go!">"] _ _ _ _ (by fmt_encode) ?fits ?pa
      $$ [$Hal] as %r ⟨-, -⟩
    case pa => exact (.str _ _ _ (.str _ _ _ (.str _ _ _ .nil)))
    case fits => fmt_fits
    (try wp_auto)
    iapply HΦ
    itrivial
  (try wp_auto)
  wp_if_destruct
  · icases C4 with (%hn | ⟨%n, #A⟩)
    · simp [hn] at Hif
    (try wp_auto)
    wp_apply (wp_header h) $$ [$HhS] as %hs -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %al ⟨Hal, -⟩
    (try wp_auto)
    wp_apply fmt.wp_Sprintf_pure _root_.Perennial.fmt.wp_Sprintf go!"header:<%s> auth_user_add:<name:%s>"
      [.lit go!"header:<", .dir none _root_.Perennial.fmt.verb_s, .lit go!"> auth_user_add:<name:", .dir none _root_.Perennial.fmt.verb_s, .lit go!">"] _ _ _ _ (by fmt_encode) ?fits ?pa
      $$ [$Hal] as %r ⟨-, -⟩
    case pa => exact (.str _ _ _ (.str _ _ _ .nil))
    case fits => fmt_fits
    (try wp_auto)
    iapply HΦ
    itrivial
  (try wp_auto)
  wp_if_destruct
  · icases C5 with (%hn | ⟨%n, #A⟩)
    · simp [hn] at Hif
    (try wp_auto)
    wp_apply (wp_header h) $$ [$HhS] as %hs -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %al ⟨Hal, -⟩
    (try wp_auto)
    wp_apply fmt.wp_Sprintf_pure _root_.Perennial.fmt.wp_Sprintf go!"header:<%s> auth_user_change_password:<name:%s>"
      [.lit go!"header:<", .dir none _root_.Perennial.fmt.verb_s, .lit go!"> auth_user_change_password:<name:", .dir none _root_.Perennial.fmt.verb_s, .lit go!">"] _ _ _ _ (by fmt_encode) ?fits ?pa
      $$ [$Hal] as %r ⟨-, -⟩
    case pa => exact (.str _ _ _ (.str _ _ _ .nil))
    case fits => fmt_fits
    (try wp_auto)
    iapply HΦ
    itrivial
  (try wp_auto)
  wp_if_destruct
  · icases Hput with (%hn | ⟨%c, #Hc⟩)
    · simp [hn] at Hif
    (try wp_auto)
    wp_apply (wp_header h) $$ [$HhS] as %hs -
    wp_apply (wp_putL _ c) $$ [$Hc] as %lp %ks %n ⟨#Hlp, -, #Hks⟩
    wp_apply (wp_putS lp _ c.key) $$ [$Hlp $Hks] as %ps -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %al ⟨Hal, -⟩
    (try wp_auto)
    wp_apply fmt.wp_Sprintf_pure _root_.Perennial.fmt.wp_Sprintf go!"header:<%s> put:<%s>"
      [.lit go!"header:<", .dir none _root_.Perennial.fmt.verb_s, .lit go!"> put:<", .dir none _root_.Perennial.fmt.verb_s, .lit go!">"] _ _ _ _ (by fmt_encode) ?fits ?pa
      $$ [$Hal] as %r ⟨-, -⟩
    case pa => exact (.str _ _ _ (.str _ _ _ .nil))
    case fits => fmt_fits
    (try wp_auto)
    iapply HΦ
    itrivial
  (try wp_auto)
  wp_if_destruct
  · icases Htxn with (%hn | ⟨%t, %c, #Ht, #Hc⟩)
    · simp [hn] at Hif
    (try wp_auto)
    wp_apply (wp_header h) $$ [$HhS] as %hs -
    wp_apply (wp_txnL _ t) $$ [$Ht Hc] as %lp #Hlp
    · iexists c; iexact Hc
    iunfold txn.stringerOk at Hlp
    icases Hlp with ⟨%si, %Hsi, #HS⟩
    cases Hsi
    wp_apply HS as %ps -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %al ⟨Hal, -⟩
    (try wp_auto)
    wp_apply fmt.wp_Sprintf_pure _root_.Perennial.fmt.wp_Sprintf go!"header:<%s> txn:<%s>"
      [.lit go!"header:<", .dir none _root_.Perennial.fmt.verb_s, .lit go!"> txn:<", .dir none _root_.Perennial.fmt.verb_s, .lit go!">"] _ _ _ _ (by fmt_encode) ?fits ?pa
      $$ [$Hal] as %r ⟨-, -⟩
    case pa => exact (.str _ _ _ (.str _ _ _ .nil))
    case fits => fmt_fits
    (try wp_auto)
    iapply HΦ
    itrivial
  (try wp_auto)
  wp_apply (wp_req p rq) $$ [$Hfull $Huf] as %r -
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
