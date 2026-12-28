/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/InternalRaftStringer__String.lean`: the switch, each case's `Sprintf`
over the header's text and the fields it names (the put and the transaction redacted), and the default case the whole
request's text (`apply.irrText`). (2026-12-28: until then the trust boundary, the axiom
`InternalRaftStringer.String.implOk`.)
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftStringer__String
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestHeader__String
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftRequest__String
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.NewLoggablePutRequest
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.loggablePutRequest__String
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.txnRequestStringer__String
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.IrrStringer
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbText.RedactLemmas
public import Proof.fmt.SprintfPure

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 4000000 in
theorem InternalRaftStringer.String.wp_proof
    (wp_HeaderString : RequestHeader.String.spec (GF := GF) (hG := hG))
    (wp_RequestString : InternalRaftRequest.String.spec (GF := GF) (hG := hG))
    (wp_NewLoggablePutRequest : NewLoggablePutRequest.spec (GF := GF) (hG := hG))
    (wp_putString : loggablePutRequest.String.spec (GF := GF) (hG := hG))
    (wp_txnString : txnRequestStringer.String.spec (GF := GF) (hG := hG))
    (wp_Sprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG)) :
    InternalRaftStringer.String.spec (GF := GF) (hG := hG) := by
  intro sp p
  wp_start as ⟨#Hsp, %Hp, %rq, #Hrq, #Hu⟩
  iunfold apply.irrUfIs at Hu
  icases Hu with ⟨%c, #Huf, #HTx, %Hc⟩
  obtain ⟨hv, -, -, hs⟩ := Hc
  ihave ⟨%lh, #FHeader, #HH⟩ := apply.irrHeader_text p rq c hv $$ [Hrq Huf]
  · iframe Hrq Huf
  ihave ITxn := apply.irrTxn_redact p c hs $$ HTx
  ihave #Hw := apply.internalRaftRequestFullIs_weak p rq $$ Hrq
  iunfold apply.internalRaftRequestIs at Hw
  icases Hw with ⟨-, -, -, -, IPut, -, -, -, ILeaseGrant, ILeaseRevoke, -, -, -, -, -, -, -, IAuthenticate, IAuthUserAdd,
    -, -, IAuthUserChangePassword, -⟩
  iStructNamed Hsp
  wp_auto
  icases ILeaseGrant with ⟨%lLeaseGrant, #FLeaseGrant, #RLeaseGrant⟩
  try wp_auto
  wp_if_destruct
  · ihave ⟨%a, #Ra⟩ := apply.optReqIs_nonnil _ _ _ (by simpa using Hif) $$ RLeaseGrant
    iunfold apply.leaseGrantIs at Ra
    icases Ra with ⟨-, #A1, #A2⟩
    try wp_auto
    wp_apply wp_HeaderString $$ [$Hpkg $HH] as %sh -
    try wp_auto
    wp_apply (wp_slice_literal (l := [_, _, _]))
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    try wp_auto
    wp_apply fmt.wp_Sprintf_pure wp_Sprintf go!"header:<%s> lease_grant:<ttl:%d-second id:%016x>"
      [.lit go!"header:<", .dir none _root_.Perennial.fmt.verb_s, .lit go!"> lease_grant:<ttl:", .dir none _root_.Perennial.fmt.verb_d, .lit go!"-second id:", .dir (some 16) _root_.Perennial.fmt.verb_x, .lit go!">"] _ _ _ _
      (by fmt_encode) (by fmt_fits) (.str _ _ _ (.int _ _ _ _ (.int64 _) (.int _ _ _ _ (.int64 _) (.nil)))) $$ [$Hsl] as %r -
    try wp_auto
    iapply HΦ
    itrivial
  icases ILeaseRevoke with ⟨%lLeaseRevoke, #FLeaseRevoke, #RLeaseRevoke⟩
  try wp_auto
  wp_if_destruct
  · ihave ⟨%a, #Ra⟩ := apply.optReqIs_nonnil _ _ _ (by simpa using Hif) $$ RLeaseRevoke
    iunfold apply.leaseRevokeIs at Ra
    icases Ra with ⟨-, #A1⟩
    try wp_auto
    wp_apply wp_HeaderString $$ [$Hpkg $HH] as %sh -
    try wp_auto
    wp_apply (wp_slice_literal (l := [_, _]))
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    try wp_auto
    wp_apply fmt.wp_Sprintf_pure wp_Sprintf go!"header:<%s> lease_revoke:<id:%016x>"
      [.lit go!"header:<", .dir none _root_.Perennial.fmt.verb_s, .lit go!"> lease_revoke:<id:", .dir (some 16) _root_.Perennial.fmt.verb_x, .lit go!">"] _ _ _ _
      (by fmt_encode) (by fmt_fits) (.str _ _ _ (.int _ _ _ _ (.int64 _) (.nil))) $$ [$Hsl] as %r -
    try wp_auto
    iapply HΦ
    itrivial
  icases IAuthenticate with ⟨%lAuthenticate, #FAuthenticate, #RAuthenticate⟩
  try wp_auto
  wp_if_destruct
  · ihave ⟨%a, #Ra⟩ := apply.optReqIs_nonnil _ _ _ (by simpa using Hif) $$ RAuthenticate
    iunfold apply.authenticateIs at Ra
    icases Ra with ⟨-, #A1, -, #A3⟩
    try wp_auto
    wp_apply wp_HeaderString $$ [$Hpkg $HH] as %sh -
    try wp_auto
    wp_apply (wp_slice_literal (l := [_, _, _]))
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    try wp_auto
    wp_apply fmt.wp_Sprintf_pure wp_Sprintf go!"header:<%s> authenticate:<name:%s simple_token:%s>"
      [.lit go!"header:<", .dir none _root_.Perennial.fmt.verb_s, .lit go!"> authenticate:<name:", .dir none _root_.Perennial.fmt.verb_s, .lit go!" simple_token:", .dir none _root_.Perennial.fmt.verb_s, .lit go!">"] _ _ _ _
      (by fmt_encode) (by fmt_fits) (.str _ _ _ (.str _ _ _ (.str _ _ _ (.nil)))) $$ [$Hsl] as %r -
    try wp_auto
    iapply HΦ
    itrivial
  icases IAuthUserAdd with ⟨%lAuthUserAdd, #FAuthUserAdd, #RAuthUserAdd⟩
  try wp_auto
  wp_if_destruct
  · ihave ⟨%a, #Ra⟩ := apply.optReqIs_nonnil _ _ _ (by simpa using Hif) $$ RAuthUserAdd
    iunfold apply.authUserAddIs at Ra
    icases Ra with ⟨-, #A1, -⟩
    try wp_auto
    wp_apply wp_HeaderString $$ [$Hpkg $HH] as %sh -
    try wp_auto
    wp_apply (wp_slice_literal (l := [_, _]))
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    try wp_auto
    wp_apply fmt.wp_Sprintf_pure wp_Sprintf go!"header:<%s> auth_user_add:<name:%s>"
      [.lit go!"header:<", .dir none _root_.Perennial.fmt.verb_s, .lit go!"> auth_user_add:<name:", .dir none _root_.Perennial.fmt.verb_s, .lit go!">"] _ _ _ _
      (by fmt_encode) (by fmt_fits) (.str _ _ _ (.str _ _ _ (.nil))) $$ [$Hsl] as %r -
    try wp_auto
    iapply HΦ
    itrivial
  icases IAuthUserChangePassword with ⟨%lAuthUserChangePassword, #FAuthUserChangePassword, #RAuthUserChangePassword⟩
  try wp_auto
  wp_if_destruct
  · ihave ⟨%a, #Ra⟩ := apply.optReqIs_nonnil _ _ _ (by simpa using Hif) $$ RAuthUserChangePassword
    iunfold apply.authUserChangePasswordIs at Ra
    icases Ra with ⟨-, #A1, -⟩
    try wp_auto
    wp_apply wp_HeaderString $$ [$Hpkg $HH] as %sh -
    try wp_auto
    wp_apply (wp_slice_literal (l := [_, _]))
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    try wp_auto
    wp_apply fmt.wp_Sprintf_pure wp_Sprintf go!"header:<%s> auth_user_change_password:<name:%s>"
      [.lit go!"header:<", .dir none _root_.Perennial.fmt.verb_s, .lit go!"> auth_user_change_password:<name:", .dir none _root_.Perennial.fmt.verb_s, .lit go!">"] _ _ _ _
      (by fmt_encode) (by fmt_fits) (.str _ _ _ (.str _ _ _ (.nil))) $$ [$Hsl] as %r -
    try wp_auto
    iapply HΦ
    itrivial
  icases IPut with ⟨%lPut, #FPut, #RPut⟩
  try wp_auto
  wp_if_destruct
  · ihave ⟨%a, #Ra⟩ := apply.optReqIs_nonnil _ _ _ (by simpa using Hif) $$ RPut
    ihave ⟨%k, #RK⟩ := apply.putRequestIs_redact _ _ $$ Ra
    try wp_auto
    wp_apply wp_HeaderString $$ [$Hpkg $HH] as %sh -
    try wp_auto
    wp_apply wp_NewLoggablePutRequest $$ [$Hpkg $RK] as %q #Hq
    try wp_auto
    wp_apply wp_putString $$ [$Hpkg $Hq] as %sp1 -
    try wp_auto
    wp_apply (wp_slice_literal (l := [_, _]))
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    try wp_auto
    wp_apply fmt.wp_Sprintf_pure wp_Sprintf go!"header:<%s> put:<%s>"
      [.lit go!"header:<", .dir none _root_.Perennial.fmt.verb_s, .lit go!"> put:<", .dir none _root_.Perennial.fmt.verb_s, .lit go!">"] _ _ _ _
      (by fmt_encode) (by fmt_fits) (.str _ _ _ (.str _ _ _ (.nil))) $$ [$Hsl] as %r -
    try wp_auto
    iapply HΦ
    itrivial
  icases ITxn with ⟨%lTxn, #FTxn, #RTxn⟩
  try wp_auto
  wp_if_destruct
  · icases RTxn with (%Hn | ⟨%n, %k, #RK, %hk⟩)
    · exact absurd Hn (by simpa using Hif)
    try wp_auto
    wp_apply wp_HeaderString $$ [$Hpkg $HH] as %sh -
    try wp_auto
    wp_apply newTxnStringer $$ [$Hpkg] as %q #Hq
    try wp_auto
    wp_apply (wp_txnString n q _ k) $$ [$Hpkg $Hq $RK] as %st -
    · ipureintro; exact hk
    try wp_auto
    wp_apply (wp_slice_literal (l := [_, _]))
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    try wp_auto
    wp_apply fmt.wp_Sprintf_pure wp_Sprintf go!"header:<%s> txn:<%s>"
      [.lit go!"header:<", .dir none _root_.Perennial.fmt.verb_s, .lit go!"> txn:<", .dir none _root_.Perennial.fmt.verb_s, .lit go!">"] _ _ _ _
      (by fmt_encode) (by fmt_fits) (.str _ _ _ (.str _ _ _ (.nil))) $$ [$Hsl] as %r -
    try wp_auto
    iapply HΦ
    itrivial
  obtain rfl : lPut = null := by simpa using ‹¬ (true = !decide (lPut = null))›
  obtain rfl : lTxn = null := by simpa using ‹¬ (true = !decide (lTxn = null))›
  obtain rfl : lLeaseGrant = null := by simpa using ‹¬ (true = !decide (lLeaseGrant = null))›
  obtain rfl : lLeaseRevoke = null := by simpa using ‹¬ (true = !decide (lLeaseRevoke = null))›
  obtain rfl : lAuthenticate = null := by simpa using ‹¬ (true = !decide (lAuthenticate = null))›
  obtain rfl : lAuthUserAdd = null := by simpa using ‹¬ (true = !decide (lAuthUserAdd = null))›
  obtain rfl : lAuthUserChangePassword = null := by simpa using ‹¬ (true = !decide (lAuthUserChangePassword = null))›
  ihave #HT : InternalRaftRequest.textRo p $$ []
  · iapply apply.irrText p rq c hv
    iframe Hrq Huf FPut FTxn FLeaseGrant FLeaseRevoke FAuthenticate FAuthUserAdd FAuthUserChangePassword
  wp_apply wp_RequestString $$ [$Hpkg $HT] as %s -
  try wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
