/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/leasehttp/RenewHTTP.lean` (lease 7(b) Phase B, 2026-12-19; a
trust-boundary axiom from the lease-renew plan's C5, 2026-11-01, until then). Lean-first. As `TimeToLiveHTTP`'s: the
request marshalled (`proto.MarshalPb.spec`, the `LeaseKeepAliveRequest` frozen), built (`bytes.NewReader`,
`http.NewRequest` of the literal URL, `Header.Set`, `WithContext`), sent by `leasehttp`'s client
(`leasehttp.ClientDo.spec`, at the network whose every host speaks the host's protocol `P`: the request is names-only,
so every protocol admits it), its reply read (`readResponse.spec`) and decoded (`proto.UnmarshalKeepAliveResp.spec`).
Its errors: `ErrLeaseNotFound` (`404`), or apart from it (`notLeaseNotFound`: net/http's through
`transportErr_notLeaseNotFound`, the package's own `*errors.errorString`s through their message cells,
`errStr_notLeaseNotFound`, and the decode's `*pbcodec.Error` wrapped with `%w`, through `fmt.ErrorfErrsNot`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.leasehttp.RenewHTTP
public import Spec.go_etcd_io.etcd.server.v3.lease.leasehttp.ClientDo
public import Spec.go_etcd_io.etcd.server.v3.lease.leasehttp.readResponse
public import Spec.google_golang_org.protobuf.proto.UnmarshalKeepAliveResp
public import Spec.google_golang_org.protobuf.proto.MarshalPb
public import Spec.bytes.NewReader
public import Spec.fmt.ErrorfPlain
public import Spec.fmt.ErrorfErrsNotB
public import Spec.fmt.ErrorfPlainB
public import Proof.fmt.ErrorfBytes
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseKeepAliveRequest
public import Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.SenderLemmas
public import Proof.errors.ErrTree
public import Proof.errors.NewVarCell

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease.leasehttp

/-- **The request `RenewHTTP` sends**, of body `bs`: `POST host/leases`, its one header
`Content-Type: application/protobuf`. -/
abbrev leasehttp.renewHReq (host : GoString) (bs : List w8) : http.HReq :=
  ⟨go!"POST", host, go!"/leases", http.hdrSet [] go!"Content-Type" go!"application/protobuf", bs⟩

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The keep-alive request, frozen** (`&pb.LeaseKeepAliveRequest{ID: id}`, its unknown fields nil). -/
theorem leasehttp.kaReq_freeze (l : Loc)
    (v : go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveRequest) (E : CoPset)
    (hU : v.unknownFields' = slice.nil) :
    (l ↦ v : IProp GF) ⊢ |={E}=> EtcdPb.leaseKeepAliveReqRoC l ⟨v.ID', []⟩ := by
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨state, ID, unknownFields, sizeCache, -⟩
  rw [hU]
  ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  imod pbMsg_alloc go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveRequest l v.state' v.sizeCache'
    slice.nil [] E (ufWire_nil _) $$ [state sizeCache unknownFields Hnil] with #Hpb
  · iframe
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ID with #ID
  imodintro
  unfold EtcdPb.leaseKeepAliveReqRoC EtcdPb.leaseKeepAliveReqCells EtcdPb.leaseKeepAliveReqFields
  isplitr
  · ipureintro; exact Hnn
  isplitr
  · iexact ID
  isplitr
  · iexact Hpb
  ipureintro; exact ufWire_nil _

/-- The keep-alive request: a varint (`proto.Marshal`'s bound). -/
theorem leasehttp.kaReq_size (i : w64) :
    EtcdPb.leaseKeepAliveReqSize ⟨i, []⟩ < 2 ^ 48 := by
  have hv : varintSize (uint.nat i) ≤ 10 := by
    have h1 : uint.nat i < 2 ^ 64 := by unfold uint.nat; word
    have := varintSize_le_of_lt128 9 (uint.nat i) (Nat.lt_of_lt_of_le h1 (by decide))
    omega
  unfold EtcdPb.leaseKeepAliveReqSize
  simp only [List.length_nil]
  split <;> omega

/-- **An error tree with no `ErrLeaseNotFound` is not it**, as `errors.Is` sees it: `errTreeNot` at
`ErrLeaseNotFound`'s value gives `notLeaseNotFound`. -/
theorem leasehttp.notLeaseNotFound_of_tree (err : GoInterface) (y : Loc) :
    (globalAddr go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound ↦□
      (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #y : GoInterface) : IProp GF) ⊢
      errTreeNot err (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #y) -∗
      leasehttp.notLeaseNotFound err := by
  iintro #Hy #Ht
  unfold leasehttp.notLeaseNotFound
  iintro !> %e #He
  icombine He Hy gives %heq
  rw [heq]
  iunfold errTreeNot at Ht
  icases Ht with ⟨-, %S, %M, #Htree, %HS⟩
  unfold errors.noMatchTree
  iexists S, M
  isplitr
  · iexact Htree
  isplitr
  · ipureintro; exact HS
  · iintro !> %ii %_
    itrivial

end lemmas

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.leasehttp.Assumptions]

theorem leasehttp.RenewHTTP.wp_proof
    (hMar : proto.MarshalPb.spec (GF := GF) (hG := hG))
    (hUnm : proto.UnmarshalKeepAliveResp.spec (GF := GF) (hG := hG))
    (hKq : PbCodecOk (EtcdPb.pbLeaseKeepAliveReqC (GF := GF)))
    (hNR : bytes.NewReader.spec (GF := GF) (hG := hG))
    (hNewRequest : http.NewRequest_spec (GF := GF))
    (hSet : http.HeaderSet_spec (GF := GF))
    (hWithContext : http.WithContext_spec (GF := GF))
    (hDo : leasehttp.ClientDo.spec (GF := GF) (hG := hG))
    (hRR : leasehttp.readResponse.spec (GF := GF) (hG := hG))
    (hErrorf : fmt.ErrorfPlain.spec (GF := GF) (hG := hG))
    (hErrorfB : fmt.ErrorfPlainB.spec (GF := GF) (hG := hG))
    (hErrorfW : fmt.ErrorfErrsNotB.spec (GF := GF) (hG := hG)) :
    leasehttp.RenewHTTP.spec (GF := GF) (hG := hG) := by
  intro ctx cd id url host rt P hurl hhost
  wp_start as ⟨#Hde, #Hnc, #Hcc, #Hrt, #Hpa⟩
  wp_auto
  wp_apply wp_alloc as %lq Hlq
  -- `proto.Marshal(&pb.LeaseKeepAliveRequest{ID: int64(id)})`: the request frozen
  imod leasehttp.kaReq_freeze _ _ ⊤ rfl $$ Hlq with #Hro
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  have hM := hMar EtcdPb.pbLeaseKeepAliveReqC hKq lq ⟨id, []⟩ trivial (leasehttp.kaReq_size id)
  simp only [EtcdPb.pbLeaseKeepAliveReqC_ty, EtcdPb.pbLeaseKeepAliveReqC_roC] at hM
  wp_apply hM $$ [] as %d ⟨Hd, -, -⟩
  · iframe #
  try wp_auto
  try wp_func_lits
  try wp_auto
  -- `http.NewRequest("POST", url, bytes.NewReader(lreq))`, of the literal URL `http://host/leases`
  ihave #Hbytes : isPkgInit (PROP := IProp GF) pkg_id.bytes $$ []
  · iPkgInit
  wp_apply hNR d _ (DFrac.own 1) $$ [$Hd] as %lr Hlr
  try wp_auto
  wp_apply (hNewRequest go!"POST" url
      (interface.mkOk (go.GoType.PointerType _root_.Perennial.bytes.Reader.ty) #lr)
      (.fixed (pbEncC (EtcdPb.pbLeaseKeepAliveReqC (GF := GF)) ⟨id, []⟩)) host
      go!"/leases" (Or.inr ⟨hurl, Or.inl rfl⟩) hhost (by decide) (Or.inl rfl))
    $$ [Hlr] as %req ⟨Hreq, Hstr⟩
  · rw [http.bodyHas_fixed]
    unfold http.readerHas
    iright; iright
    iexists lr
    iframe Hlr
    ipureintro; rfl
  try wp_auto
  -- `req = req.WithContext(ctx)` (before the header, in `RenewHTTP`)
  wp_apply hWithContext req _ (.fixed _) ctx $$ [$Hreq $Hstr] as %req' ⟨Hreq, Hstr, #Hrctx⟩
  try wp_auto
  -- `req.Header.Set("Content-Type", "application/protobuf")`
  iunfold http.reqOwn at Hreq
  icases Hreq with ⟨%hm, #Hhf, Hhm, Hrest, %Hcan0⟩
  ihave #Phttp : isPkgInit (PROP := IProp GF) pkg_id.net.http $$ []
  · iPkgInit
  try wp_auto
  wp_apply (hSet hm _ _ _) $$ [Hhm] as Hhm
  · iframe
  try wp_auto
  ihave Hreq : http.reqOwn req' (leasehttp.renewHReq host
      (pbEncC (EtcdPb.pbLeaseKeepAliveReqC (GF := GF)) ⟨id, []⟩)) $$ [Hhm Hrest]
  · iunfold http.reqOwn
    iexists hm
    simp only [http.reqRest, http.Body.bytes]
    isplitr
    · iexact Hhf
    isplitl [Hhm]
    · iexact Hhm
    isplitl [Hrest]
    · iexact Hrest
    · ipureintro; exact http.hdrsCanon_hdrSet _ _ _ http.hdrsCanon_nil (by decide)
  -- the client: `clientAt`, its `CheckRedirect` etcd's (`redirLastOk`)
  ihave #Hhi := net.http.httpInit_access $$ Phttp
  iunfold net.http.httpInit at Hhi
  iunfold EtcdGrove.errorsNewVar at Hhi
  icases Hhi with ⟨%xu, #Hxu, -⟩
  ipersist «$r0»
  ihave #Hcl : (∃ cr, http.clientAt «$r0_ptr» rt (W64 0) cr ∗ http.redirLastOk cr : IProp GF) $$ []
  · iexists _
    isplitl
    · iunfold http.clientAt
      rw [show (W64 0 : w64) = 0 from rfl,
        show (zero_val _root_.Perennial.net.http.CookieJar : GoInterface) = GoInterface.nil from rfl]
      iexact «$r0»
    · iunfold http.redirLastOk
      imodintro
      iintro %r %via %Φr HΦr
      wp_auto
      iapply HΦr
      iexact Hxu
  icases Hcl with ⟨%cr, #Hcli, #Hredir⟩
  -- the package facts: `ErrLeaseNotFound` (its leaf and its message cell), `ErrLeaseHTTPTimeout`'s cell
  ihave #Plz : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
  · iPkgInit
  ihave Hli : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Plz
  icases Hli with ⟨#HNF, -, -, -, -, -, -, #CLNF, -⟩
  ihave Hlh : (go_etcd_io.etcd.server.v3.lease.leasehttp.leasehttpInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hlh with ⟨-, -, -, -, #HTO⟩
  -- `cc.Do(req)`: at the network whose every host speaks `P`, with a fresh ticket; the request is names-only
  iunfold transport.peerRtOk at Hrt
  icases Hrt with ⟨%t, %Hrteq, #Hrtall⟩
  subst Hrteq
  ihave #Hrtk := Hrtall $$ %(⟨fun _ => P⟩ : http.HttpNet GF)
  ihave #Hpa0 := Hpa
  iunfold http.httpProtoAt at Hpa0
  icases Hpa0 with ⟨#Hg, -⟩
  iunfold http.httpProtoAtG at Hg
  icases Hg with ⟨%Hok, -⟩
  ihave Htk0 := http.reqTicket_alloc (GF := GF)
  imod Htk0 with ⟨%γk, Htk⟩
  have hnames : http.namesOnlyReq (leasehttp.renewHReq host
      (pbEncC (EtcdPb.pbLeaseKeepAliveReqC (GF := GF)) ⟨id, []⟩)) := by
    refine ⟨Or.inl rfl, ?_, fun h => absurd h.2 (show go!"/leases" ≠ go!"/leases/internal" by decide), ?_⟩
    · show ∀ kv ∈ http.hdrSet [] go!"Content-Type" go!"application/protobuf", kv.1 ∈ http.namesOnlyHdrKeys
      decide
    · show ¬ go!"/members/promote/" <+: go!"/leases"
      decide
  have hstr := (Hok.2 _ hnames).1
  ihave #Hpreq : P.req (leasehttp.renewHReq host
      (pbEncC (EtcdPb.pbLeaseKeepAliveReqC (GF := GF)) ⟨id, []⟩)) γk $$ []
  · iapply (Hok.2 _ hnames).2 γk
  wp_apply (hDo ⟨fun _ => P⟩ «$r0_ptr» _
      ⟨go.GoType.PointerType _root_.Perennial.net.http.Transport.ty, #t⟩ cr req' (leasehttp.renewHReq host
      (pbEncC (EtcdPb.pbLeaseKeepAliveReqC (GF := GF)) ⟨id, []⟩)) γk
      (pbEncC (EtcdPb.pbLeaseKeepAliveReqC (GF := GF)) ⟨id, []⟩) ctx cd rfl rfl)
    $$ [Hreq Hstr Htk] as %resp %err Hres
  · iframe Hcli Hredir Hrtk Htk
    isplitl [Hreq Hstr]
    · iunfold leasehttp.doReq
      iframe Hreq Hstr Hrctx Hde Hnc Hcc
    isplitr
    · ipureintro; exact hstr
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
      iright; iright
      isplitr
      · ipureintro; exact Herr
      iapply leasehttp.transportErr_notLeaseNotFound ctx cd
      iframe #
  subst Hnil
  wp_auto
  -- `b, err := readResponse(resp)`
  wp_apply (hRR ⟨fun _ => P⟩ resp st rd _ (leasehttp.renewHReq host
      (pbEncC (EtcdPb.pbLeaseKeepAliveReqC (GF := GF)) ⟨id, []⟩)) γk
      (show go!"POST" ≠ go!"HEAD" by decide) (show go!"POST" ≠ go!"CONNECT" by decide)) $$ [Hrr] as %b %rerr Hrres
  · iframe Hra Hrr Hrc
  icases Hrres with (⟨%Hrerr, %bs, Hb, %Hblen, -⟩ | ⟨%Hrerr, #HrS, #HrE⟩ |
    ⟨%x, %msg, %Hx, #Hxc, #HxM⟩)
  rotate_left
  · -- the body's read failed: net/http's error
    cases rerr with
    | nil => exact absurd rfl Hrerr
    | ok ei =>
      wp_auto
      iapply HΦ
      iright; iright
      isplitr
      · ipureintro; exact Hrerr
      ihave #Hte := Hre $$ HrE
      iapply leasehttp.transportErr_notLeaseNotFound ctx cd
      iframe #
  · -- too long a body: `readResponse`'s own error
    obtain ⟨Hx, Hpfx⟩ := Hx
    subst Hx
    wp_auto
    iapply HΦ
    iright; iright
    isplitr
    · ipureintro; exact nofun
    iapply leasehttp.errStr_notLeaseNotFound x msg
      (fun h => by subst h; exact absurd Hpfx (by decide)) $$ CLNF Hxc
  -- the reply read whole: its status
  subst Hrerr
  iunfold http.respAt at Hra
  icases Hra with ⟨#HSC, -, -, -⟩
  wp_auto
  wp_if_destruct
  · -- `408`: `ErrLeaseHTTPTimeout`
    iunfold EtcdGrove.errVarCell at HTO
    icases HTO with ⟨%xt, #Hxt, #Hxtc⟩
    wp_auto
    iapply HΦ
    iright; iright
    isplitr
    · ipureintro; exact nofun
    iapply leasehttp.errStr_notLeaseNotFound xt _ (by decide) $$ CLNF Hxtc
  try wp_auto
  wp_if_destruct
  · -- `404`: the lessor's `ErrLeaseNotFound`
    ihave #Hv : errVarLeaf (GF := GF) go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound $$ []
    · iunfold go_etcd_io.etcd.server.v3.lease.leaseErrVar at HNF
      iunfold errVarLeaf; iunfold errLeaf; iunfold errMsgOk; iexact HNF
    ihave ⟨%e, #He, #Hae⟩ := errVarLeaf_get _ $$ Hv
    wp_auto
    iapply HΦ
    iright; ileft
    isplitr
    · ipureintro; exact nofun
    iexact Hae
  try wp_auto
  wp_if_destruct
  rotate_left
  · -- another status: `fmt.Errorf("lease: unknown error(%s)", b)`, `b` a `[]byte` lent to it
    ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
    · iPkgInit
    try wp_auto
    wp_apply wp_slice_literal (V := GoInterface)
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    ihave Hbo := (fmt.bytesOwn_lend1 (GF := GF) b bs (DFrac.own 1)).1 $$ Hb
    wp_apply (hErrorfB (fmt.lend1 (interface.mkOk (go.GoType.SliceType go.byte) #b) bs) (DFrac.own 1) _ _ _ _
        ⟨_, rfl, by decide⟩) $$ [Hasl Hbo]
      as %x ⟨-, -, %msg, #Hxc, %Hpfx, #HxM⟩
    · iframe #; iframe Hasl Hbo
      iapply fmt.argsOkB_allLent (by rfl) (by simp)
    try wp_auto
    iapply HΦ
    iright; iright
    isplitr
    · ipureintro; exact nofun
    iapply leasehttp.errStr_notLeaseNotFound x msg
      (fun h => by subst h; exact absurd Hpfx (by decide)) $$ CLNF Hxc
  -- a `200`: `proto.Unmarshal(b, lresp)`
  have hU := hUnm b bs (DFrac.own 1) «$r0_ptr»
  simp only [EtcdPb.pbLeaseKeepAliveRespC_blank] at hU
  wp_apply hU $$ [$Hb $«$r0»] as %uerr ⟨Hb, Hdec⟩
  icases Hdec with (⟨%Hun, %v, Hq⟩ | ⟨%ue, %Hun, #Hueok, #HuT, #HuN⟩)
  · -- decoded: its `ID`
    subst Hun
    iStructNamed Hq
    try wp_auto
    wp_if_destruct
    · -- its `ID` is `id`: the TTL
      iapply HΦ
      ileft
      ipureintro; rfl
    · -- another `ID`: `fmt.Errorf("lease: renew id mismatch")`
      ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
      · iPkgInit
      wp_apply hErrorf _ slice.nil [] (DFrac.own 1) (by refine ⟨_, rfl, ?_⟩; decide) $$ []
        as %x ⟨-, %msg, #Hxc, %Hpfx, #HxM⟩
      · iframe #
        isplitr
        · iapply ownSlice_nil
        fmt_args_intro
        try itrivial
      try wp_auto
      iapply HΦ
      iright; iright
      isplitr
      · ipureintro; exact nofun
      iapply leasehttp.errStr_notLeaseNotFound x msg
        (fun h => by subst h; exact absurd Hpfx (by decide)) $$ CLNF Hxc
  · -- undecodable: ``fmt.Errorf(`lease: %w. data = "%s"`, err, b)``, a `*fmt.wrapError` of the decode's
    -- error, whose tree has no `ErrLeaseNotFound`
    ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
    · iPkgInit
    iunfold EtcdGrove.errVarCell at CLNF
    icases CLNF with ⟨%y, #Hy, #Hyc⟩
    obtain ⟨Hun, Huty⟩ := Hun
    subst Hun
    have hne : GoInterface.ok ue ≠ interface.mkOk (go.GoType.SliceType go.byte) #b := by
      intro h
      unfold interface.mkOk at h
      injection h with h
      have := congrArg GoInterfaceOk.ty h
      rw [Huty] at this
      cases this
    try wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    ihave Hbo := (fmt.bytesOwn_lend1_pair (GF := GF) _ b bs (DFrac.own 1) hne).1 $$ Hb
    wp_apply hErrorfW (fmt.lend1 (interface.mkOk (go.GoType.SliceType go.byte) #b) bs) (DFrac.own 1) _ _
        [GoInterface.ok ue, interface.mkOk (go.GoType.SliceType go.byte) #b] [ue] ue
        (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #y) ?wf ?ww (by simp)
        (errorString_target y) $$ [Hasl Hbo] as %werr ⟨-, -, #HwN, -⟩
    case wf => errargs_wfB [fmt.lend1_self]
    case ww => wraps_err
    · iframe
      isplitl []
      · iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => errOk (GF := GF) e)).2
        iexact Hueok
      iframe HuT
      iapply HuN
    try wp_auto
    iapply HΦ
    iright; iright
    isplitr
    · ipureintro; exact nofun
    iapply leasehttp.notLeaseNotFound_of_tree _ y $$ Hy HwN

end proof

end EtcdGrove
end Perennial
