/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/HashByRev.lean` (#99, helper "http", 2026-12-19). Lean-first.
As `leasehttp.RenewHTTP`'s: the request marshalled (`MarshalHashKVRequestPtr.spec`, its bytes `hkvReqJson rev`),
built (`bytes.NewReader`, `http.NewRequest` of the literal URL `"http://" + host + "/members/hashkv"`,
`NewRequest_spec`'s literal form), its context set with its `Cancel` lent (`WithContextCancel_spec`), its two headers set,
`req.Cancel = ctx.Done()` (closing the copy with `cancelFromDone`), sent by `leasehttp`'s client
(`leasehttp.ClientDo.spec`, at the network whose every host speaks the host's protocol `P`, which takes the
request, `hkvReqAdmit`), the body read whole (`io.ReadAll` over the bounded body reader, `hkvBodyReaderOk` and
`hkvProtoLen`), and at a `200` decoded (`UnmarshalHashKVResponsePtr.spec`: the body is `hkvJson x` with
`□ Hk (hkvReqRev R) x`, `hkvProtoContent`, and the handler decodes the request back to `rev`,
`hkvDecode_reqJson`). Its errors: net/http's (`errStrOk`), the `rpctypes` errors (`EtcdError`s), and
`fmt.Errorf`'s `*errors.errorString`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.HashByRev
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashByRevDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVJsonRT
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVErrs
public import Proof.net.http.WithContextCancel
public import Spec.go_etcd_io.etcd.server.v3.lease.leasehttp.ClientDo
public import Spec.encoding.json.MarshalHashKVRequestPtr
public import Spec.encoding.json.UnmarshalHashKVResponsePtr
public import Spec.bytes.NewReader
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String_ptr
public import Spec.go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError__Error
public import Perennial.Spec.strings.Contains
public import Perennial.Spec.io.ReadAll
public import Spec.fmt.ErrorfPlainB
public import Proof.fmt.ErrorfBytes
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ErrLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Pipe

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem HashByRev.wp_proof
    (hMar : encoding.json.MarshalHashKVRequestPtr.spec (GF := GF) (hG := hG))
    (hUnm : encoding.json.UnmarshalHashKVResponsePtr.spec (GF := GF) (hG := hG))
    (hNR : bytes.NewReader.spec (GF := GF) (hG := hG))
    (hNewRequest : http.NewRequest_spec (GF := GF))
    (hSet : http.HeaderSetPtr_spec (GF := GF))
    (hWithContext : http.WithContextCancel_spec (GF := GF))
    (hIDString : types.ID.String_ptr.spec (GF := GF) (hG := hG))
    (hDo : leasehttp.ClientDo.spec (GF := GF) (hG := hG))
    (hRead : ∀ H : http.HttpNet GF, http.respRead_spec H)
    (hClose : ∀ H : http.HttpNet GF, http.RespClose_spec H)
    (hReadAll : _root_.Perennial.io.ReadAll.spec (GF := GF) (hG := hG))
    (hContains : strings.Contains.spec (GF := GF) (hG := hG))
    (hErrorfB : fmt.ErrorfPlainB.spec (GF := GF) (hG := hG))
    (hEE : rpctypes.EtcdError.Error.spec (GF := GF) (hG := hG))
    (htel : transportErrEtcdTree.law (GF := GF)) :
    HashByRev.spec (GF := GF) (hG := hG) := by
  intro ctx cd cid cc rt cr url host rev P Hk hurl hhost hcl
  wp_start as ⟨#Hde, #Hnc, #Hcc, #Hcli, #Hredir, #Hrt, #Hpa⟩
  obtain ⟨hadm, hcont, hlen⟩ := hcl
  ihave #Pjson : isPkgInit (PROP := IProp GF) pkg_id.encoding.json $$ []
  · iPkgInit
  ihave #Pbytes : isPkgInit (PROP := IProp GF) pkg_id.bytes $$ []
  · iPkgInit
  ihave #Phttp : isPkgInit (PROP := IProp GF) pkg_id.net.http $$ []
  · iPkgInit
  ihave #Ptypes : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  -- `json.Marshal(&pb.HashKVRequest{Revision: rev})`
  wp_apply (hMar «$r0_ptr» (DFrac.own 1) _) $$ [$«$r0»] as %d ⟨-, Hd⟩
  try wp_auto
  -- `http.NewRequest("GET", url + "/members/hashkv", bytes.NewReader(hashReqBytes))`
  wp_apply hNR d _ (DFrac.own 1) $$ [$Hd] as %lr Hlr
  try wp_auto
  wp_apply (hNewRequest go!"GET" (url ++ go!"/members/hashkv")
      (interface.mkOk (go.GoType.PointerType _root_.Perennial.bytes.Reader.ty) #lr)
      (.fixed (hkvReqJson rev)) host hkvPath
      (Or.inr ⟨by rw [hurl]; simp [hkvPath], Or.inr (Or.inl rfl)⟩) hhost (by unfold hkvPath; decide) (Or.inr rfl))
    $$ [Hlr] as %req ⟨Hreq, Hstr⟩
  · rw [http.bodyHas_fixed]
    unfold http.readerHas
    iright; iright
    iexists lr
    iframe Hlr
    ipureintro; rfl
  try wp_auto
  -- `req = req.WithContext(ctx)`, its `Cancel` lent
  wp_apply hWithContext req _ (.fixed _) ctx $$ [$Hreq $Hstr] as %req' ⟨Hstr, #Hrctx, %hm, %old, #Hhf, Hhm, %Hcan0, Hcan, Hclose⟩
  try wp_auto
  -- `req.Header.Set("Content-Type", "application/json")`, `req.Header.Set("X-Etcd-Cluster-ID", cid.String())`
  wp_apply (hSet _ hm [] _ _) $$ [Hhm] as Hhm
  · iframe; iframe #
  try wp_auto
  wp_apply (hIDString cid_ptr (DFrac.own 1) cid) $$ [$cid] as %cs ⟨cid, %Hcs⟩
  try wp_auto
  wp_apply (hSet _ hm _ _ _) $$ [Hhm] as Hhm
  · iframe; iframe #
  try wp_auto
  -- `req.Cancel = ctx.Done()`
  ihave #Hde0 := Hde
  iunfold v3rpc.ctxDoneErr at Hde0
  icases Hde0 with ⟨-, #HDone, -⟩
  wp_apply HDone as %ch %γch #Hcd
  try wp_auto
  imod Hclose $$ %ch Hcan [] with Hrest
  · iright
    iunfold http.cancelFromDone
    iexists cd, γch
    iframe Hcd
    iintro !> %Φ' _ HΦ'
    iapply HDone $$ [] HΦ'
    itrivial
  subst Hcs
  ihave Hreq : http.reqOwn req' (hkvHReq host cid rev) $$ [Hhm Hrest]
  · iunfold http.reqOwn
    iexists hm
    simp only [http.reqRest, http.Body.bytes]
    isplitr
    · iexact Hhf
    isplitl [Hhm]
    · iexact Hhm
    isplitl [Hrest]
    · iexact Hrest
    · ipureintro
      exact http.hdrsCanon_hdrSet _ _ _ (http.hdrsCanon_hdrSet _ _ _ http.hdrsCanon_nil (by decide)) (by decide)
  -- `cc.Do(req)`: at the network whose every host speaks `P`, with a fresh ticket; `P` takes the request
  iunfold transport.peerRtOk at Hrt
  icases Hrt with ⟨%t, %Hrteq, #Hrtall⟩
  subst Hrteq
  ihave #Hrtk := Hrtall $$ %(⟨fun _ => P⟩ : http.HttpNet GF)
  ihave Htk0 := http.reqTicket_alloc (GF := GF)
  imod Htk0 with ⟨%γk, Htk⟩
  have hR := hadm (hkvHReq host cid rev) rfl rfl (by
    intro kv hkv
    rcases hkv_mem_hdrSet _ _ _ _ hkv with hkv | hkv
    · rcases hkv_mem_hdrSet _ _ _ _ hkv with hkv | hkv
      · cases hkv
      · subst hkv
        exact List.mem_map_of_mem (f := http.canonKey)
          (show go!"Content-Type" ∈ [go!"Content-Type", go!"X-Etcd-Cluster-ID"] by decide)
    · subst hkv
      exact List.mem_map_of_mem (f := http.canonKey)
        (show go!"X-Etcd-Cluster-ID" ∈ [go!"Content-Type", go!"X-Etcd-Cluster-ID"] by decide))
  ihave #Hpreq : P.req (hkvHReq host cid rev) γk $$ []
  · iapply hR.2 γk
  wp_apply (hDo ⟨fun _ => P⟩ cc _
      ⟨go.GoType.PointerType _root_.Perennial.net.http.Transport.ty, #t⟩ cr req' (hkvHReq host cid rev) γk
      (hkvReqJson rev) ctx cd rfl rfl)
    $$ [Hreq Hstr Htk] as %resp %err Hres
  · iframe Hcli Hredir Hrtk Htk
    isplitl [Hreq Hstr]
    · iunfold leasehttp.doReq
      iframe Hreq Hstr Hrctx Hde Hnc Hcc
    isplitr
    · ipureintro; exact hR.1
    isplitr
    · iexact Hpa
    · imodintro; iexact Hpreq
  iunfold leasehttp.doResp at Hres
  icases Hres with (⟨%Herr, #HerrS, #Hte⟩ | ⟨%Hnil, %st, %rd, #Hra, #Hrw, Hrr, #Hrc, #Hre⟩)
  · -- `Do` failed: its error, net/http's
    cases err with
    | nil => exact absurd rfl Herr
    | ok ei =>
    wp_auto
    iapply HΦ
    iright
    isplitr
    · ipureintro; exact ⟨rfl, Herr⟩
    iunfold hkvErrOk
    iframe HerrS
    iapply htel ctx _
    isplitr
    · iexact Hcc
    · iexact Hte
  subst Hnil
  ihave #Hra0 := Hra
  iunfold http.respAt at Hra0
  icases Hra0 with ⟨#HSC, -, #Hbody, %Hrdnn⟩
  cases rd with
  | nil => exact absurd rfl Hrdnn
  | ok ri =>
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave #Heof0 := _root_.Perennial.io.eof_of_init $$ Hio
  iunfold errors.newVar at Heof0
  icases Heof0 with ⟨%xe, #Heof, -⟩
  have heofTy : _root_.Perennial.io.ptrTyped
      (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xe) := by
    intro ii T h _; cases h; exact ⟨xe, rfl⟩
  try wp_auto
  -- `b, err := io.ReadAll(resp.Body)`: the body, at most `2^60` bytes (`hkvProtoLen`)
  ihave #Hbr := hkvBodyReaderOk ⟨fun _ => P⟩ (hRead _) ri (hkvHReq host cid rev) γk st
    (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xe)
    (fun w => hlen _ γk st w rfl) $$ Heof
  wp_apply (hReadAll ri
      (fun r => iprop(http.respReader ⟨fun _ => P⟩ (GoInterface.ok ri) (hkvHReq host cid rev) γk st r ∗
        ⌜r.length < 2 ^ 60⌝))
      (hkvBodyE ⟨fun _ => P⟩ (GoInterface.ok ri) (hkvHReq host cid rev) γk st
        (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xe))
      [] (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xe)
      (fun r => by iintro ⟨-, %h⟩; ipureintro; exact h))
    $$ [Hrr] as %sl %rerr ⟨%ys, Hsl, ⟨Hrr, %Hys⟩, Hres⟩
  · iframe #
    iframe Hrr
    ipureintro; simp
  simp only [List.nil_append] at Hys ⊢
  icases Hres with (⟨%Hrn, #HE⟩ | ⟨%Hrn, #HE⟩)
  rotate_left
  · -- the body's read failed: its error, net/http's
    cases rerr with
    | nil => exact absurd rfl Hrn.1
    | ok ei =>
    iunfold hkvBodyE at HE
    icases HE with ⟨#HeS, #HeR, -⟩
    wp_auto
    wp_apply (hClose _ (GoInterface.ok ri) ri _ γk st ys rfl) $$ [$Hrr] as %cerr -
    try wp_auto
    iapply HΦ
    iright
    isplitr
    · ipureintro; exact ⟨rfl, Hrn.1⟩
    iunfold hkvErrOk
    iframe HeS
    iapply htel ctx _
    isplitr
    · iexact Hcc
    · iapply Hre $$ HeR
  subst Hrn
  iunfold hkvBodyE at HE
  icases HE with ⟨-, -, #Hwhole⟩
  have hmeth : (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xe : GoInterface) =
      interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xe ∧
      (hkvHReq host cid rev).meth ≠ go!"HEAD" ∧ (hkvHReq host cid rev).meth ≠ go!"CONNECT" :=
    ⟨rfl, by show go!"GET" ≠ go!"HEAD"; decide, by show go!"GET" ≠ go!"CONNECT"; decide⟩
  ihave #Hw := Hwhole $$ %hmeth
  -- the errors' facts: mvcc's two messages, rafthttp's mismatch message, the three `rpctypes` errors
  ihave #Pmv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
  · iPkgInit
  ihave Hmi : (go_etcd_io.etcd.server.v3.storage.mvcc.mvccInit (GF := GF) : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pmv
  icases Hmi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HnvC, #HnvF, -⟩
  iunfold EtcdGrove.errorsNewVar at HnvC HnvF
  icases HnvC with ⟨%xc, #Hxc, #HEc⟩
  icases HnvF with ⟨%xf, #Hxf, #HEf⟩
  ihave #Praft : isPkgInit (PROP := IProp GF)
    pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp $$ []
  · iPkgInit
  ihave Hri : (go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.rafthttpInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Praft
  icases Hri with ⟨-, -, -, -, -, -, -, #HCM, -⟩
  iunfold errorsNewVar at HCM
  icases HCM with ⟨%xCM, #HxCM, #HECM⟩
  ihave #Prpc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
  · iPkgInit
  ihave ⟨⟨%eC, #HeC, %HnC, #HokC⟩, ⟨%eF, #HeF, %HnF, #HokF⟩, ⟨%eM, #HeM, %HnM, #HokM⟩⟩ := rpctypes_hkvErrs hEE $$ Prpc
  ihave #Pstrings : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  wp_auto
  wp_if_destruct
  · -- `400`
    wp_apply wp_bytes_to_string _ _ (DFrac.own 1) $$ [$Hsl] as Hsl
    try wp_auto
    wp_apply HEc
    wp_apply hContains
    wp_if_destruct
    · -- its body names `ErrCompacted`: `rpctypes.ErrCompacted`
      try wp_auto
      wp_apply (hClose _ (GoInterface.ok ri) ri _ γk _ ys rfl) $$ [$Hrr] as %cerr -
      try wp_auto
      iapply HΦ
      iright
      isplitr
      · ipureintro; exact ⟨rfl, HnC⟩
      iexact HokC
    try wp_auto
    wp_apply wp_bytes_to_string _ _ (DFrac.own 1) $$ [$Hsl] as Hsl
    try wp_auto
    wp_apply HEf
    wp_apply hContains
    wp_if_destruct
    · -- its body names `ErrFutureRev`: `rpctypes.ErrFutureRev`
      try wp_auto
      wp_apply (hClose _ (GoInterface.ok ri) ri _ γk _ ys rfl) $$ [$Hrr] as %cerr -
      try wp_auto
      iapply HΦ
      iright
      isplitr
      · ipureintro; exact ⟨rfl, HnF⟩
      iexact HokF
    · try wp_auto
      -- another status: `fmt.Errorf("unknown error: %s", b)`, `b` lent to it
      ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
      · iPkgInit
      try wp_auto
      wp_apply wp_slice_literal (V := GoInterface)
      isplitr
      · ipureintro; rfl
      iintro %asl ⟨Hasl, -⟩
      ihave Hbo := (fmt.bytesOwn_lend1 (GF := GF) sl ys (DFrac.own 1)).1 $$ Hsl
      wp_apply (hErrorfB (fmt.lend1 (interface.mkOk (go.GoType.SliceType go.byte) #sl) ys) (DFrac.own 1) _ _ _ _
          ⟨_, rfl, by decide⟩) $$ [Hasl Hbo]
        as %x ⟨-, -, %msg, #Hxc', %Hpfx, #HxM⟩
      · iframe #; iframe Hasl Hbo
        iapply fmt.argsOkB_allLent (by rfl) (by simp)
      try wp_auto
      wp_apply (hClose _ (GoInterface.ok ri) ri _ γk _ ys rfl) $$ [$Hrr] as %cerr -
      try wp_auto
      iapply HΦ
      iright
      isplitr
      · ipureintro; exact ⟨rfl, nofun⟩
      iapply errorString_hkvErrOk x msg $$ HxM
  try wp_auto
  wp_if_destruct
  · -- `412`
    wp_apply wp_bytes_to_string _ _ (DFrac.own 1) $$ [$Hsl] as Hsl
    try wp_auto
    wp_apply HECM
    wp_apply hContains
    wp_if_destruct
    · -- its body names the cluster mismatch: `rpctypes.ErrClusterIDMismatch`
      try wp_auto
      wp_apply (hClose _ (GoInterface.ok ri) ri _ γk _ ys rfl) $$ [$Hrr] as %cerr -
      try wp_auto
      iapply HΦ
      iright
      isplitr
      · ipureintro; exact ⟨rfl, HnM⟩
      iexact HokM
    · try wp_auto
      -- another status: `fmt.Errorf("unknown error: %s", b)`, `b` lent to it
      ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
      · iPkgInit
      try wp_auto
      wp_apply wp_slice_literal (V := GoInterface)
      isplitr
      · ipureintro; rfl
      iintro %asl ⟨Hasl, -⟩
      ihave Hbo := (fmt.bytesOwn_lend1 (GF := GF) sl ys (DFrac.own 1)).1 $$ Hsl
      wp_apply (hErrorfB (fmt.lend1 (interface.mkOk (go.GoType.SliceType go.byte) #sl) ys) (DFrac.own 1) _ _ _ _
          ⟨_, rfl, by decide⟩) $$ [Hasl Hbo]
        as %x ⟨-, -, %msg, #Hxc', %Hpfx, #HxM⟩
      · iframe #; iframe Hasl Hbo
        iapply fmt.argsOkB_allLent (by rfl) (by simp)
      try wp_auto
      wp_apply (hClose _ (GoInterface.ok ri) ri _ γk _ ys rfl) $$ [$Hrr] as %cerr -
      try wp_auto
      iapply HΦ
      iright
      isplitr
      · ipureintro; exact ⟨rfl, nofun⟩
      iapply errorString_hkvErrOk x msg $$ HxM
  try wp_auto
  wp_if_destruct
  rotate_left
  · -- not a `200`
    -- another status: `fmt.Errorf("unknown error: %s", b)`, `b` lent to it
    ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
    · iPkgInit
    try wp_auto
    wp_apply wp_slice_literal (V := GoInterface)
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    ihave Hbo := (fmt.bytesOwn_lend1 (GF := GF) sl ys (DFrac.own 1)).1 $$ Hsl
    wp_apply (hErrorfB (fmt.lend1 (interface.mkOk (go.GoType.SliceType go.byte) #sl) ys) (DFrac.own 1) _ _ _ _
        ⟨_, rfl, by decide⟩) $$ [Hasl Hbo]
      as %x ⟨-, -, %msg, #Hxc', %Hpfx, #HxM⟩
    · iframe #; iframe Hasl Hbo
      iapply fmt.argsOkB_allLent (by rfl) (by simp)
    try wp_auto
    wp_apply (hClose _ (GoInterface.ok ri) ri _ γk _ ys rfl) $$ [$Hrr] as %cerr -
    try wp_auto
    iapply HΦ
    iright
    isplitr
    · ipureintro; exact ⟨rfl, nofun⟩
    iapply errorString_hkvErrOk x msg $$ HxM
  -- a `200`: the body is the answer's JSON (`hkvProtoContent`); `json.Unmarshal(b, hashResp)`
  ihave #Hbody200 := hcont (hkvHReq host cid rev) γk ys rfl $$ Hw
  iunfold hkvBodyOk at Hbody200
  icases Hbody200 with ⟨%x, %Hx, #HHk⟩
  subst Hx
  have hrq : hkvReqRev (hkvHReq host cid rev) = rev := by
    unfold hkvReqRev
    rw [hkvJ.hkvDecode_reqJson rev]
  rw [hrq]
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ «$r0»
  wp_apply (hUnm sl (DFrac.own 1) x «$r0_ptr») $$ [$Hsl $«$r0»]
    as %uerr ⟨%Huerr, Hsl, %v, %h, Hv, Hh, %Hvh⟩
  · iframe #
  try subst Huerr
  try wp_auto
  wp_apply (hClose _ (GoInterface.ok ri) ri _ γk _ (hkvJson x) rfl) $$ [$Hrr] as %cerr -
  try wp_auto
  iapply HΦ
  ileft
  isplitr
  · ipureintro; rfl
  iunfold hkvRespRcvd
  iexists v, h
  iframe Hv Hh
  isplitr
  · ipureintro; exact ⟨Hnn, Hvh.1⟩
  rw [Hvh.2]
  iexact HHk

end proof

end EtcdGrove
end Perennial
